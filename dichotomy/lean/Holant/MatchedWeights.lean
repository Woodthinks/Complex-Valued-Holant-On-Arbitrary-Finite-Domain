import Holant.MatchedBasis

/-!
# Classical and quantum weights in the matched density

The trace of the state on an atom is the product of its classical
probability and its conditional shared probability. We use the same factors
on both bundles, with a separate spectral frame for each spectator.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

variable {L : Labels}

namespace Chart

variable (C : Chart A D L)

def classWeight (i : L.Index) := ∑ a : L.Row i, weight D (C.P ⟨i,a⟩)

theorem classWeight_pos (hd : D.PosDef) (i : L.Index) : 0 < C.classWeight i := by
  have hp (a : L.Row i) := weight_pos hd (C.atom ⟨i,a⟩)
  exact lt_of_lt_of_le (hp (L.base i)) (Finset.single_le_sum
    (f := fun a : L.Row i => weight D (C.P ⟨i,a⟩)) (fun a _ => (hp a).le) (Finset.mem_univ _))

theorem classWeight_total : ∑ i, C.classWeight i = trace D := by
  have h : (∑ u : L.Leaf, weight D (C.P u)) = trace D := by
    simp only [weight, ← Matrix.trace_sum, ← Matrix.mul_sum, C.total, Matrix.mul_one]
  simpa only [Fintype.sum_sigma, classWeight] using h

structure Distribution where
  p : Amplitudes L.Index
  eta : ∀ i, Amplitudes (L.Row i)
  law : ∀ i a, p.mass i * (eta i).mass a = weight D (C.P ⟨i,a⟩)

def distribution (hd : D.PosDef) (ht : trace D = 1) : C.Distribution := by
  let u (i : L.Index) (a : L.Row i) := weight D (C.P ⟨i,a⟩) / C.classWeight i
  have hu (i : L.Index) (a : L.Row i) : 0 < u i a :=
    div_pos (weight_pos hd (C.atom _)) (C.classWeight_pos hd i)
  have ht' (i : L.Index) : ∑ a, u i a = 1 := by
    unfold u
    rw [← Finset.sum_div]
    exact div_self (C.classWeight_pos hd i).ne'
  refine ⟨Amplitudes.ofMass C.classWeight (C.classWeight_pos hd) (C.classWeight_total.trans ht),
    fun i => Amplitudes.ofMass (u i) (hu i) (ht' i),?_⟩
  intro i a
  rw [Amplitudes.ofMass_eq,Amplitudes.ofMass_eq]
  exact mul_div_cancel₀ _ (C.classWeight_pos hd i).ne'

end Chart

variable [DecidableEq Y] {V : K → Matrix X Y ℂ}

/-- Assembly of the two diagonalized spectators. The conjugate frame on Y
undoes the dual-coordinate convention for the input of Φ. -/
abbrev assemble (h : Supported V) (C : Chart (fixed h.adjoint) (sigma (adj V)) L)
    (p : C.Distribution) (F : (Chart.forward h C).Fibers) (G : C.Fibers) : Blocks X Y where
  n := L.n
  a := L.a
  b i := (F i).dim
  c i := (G i).dim
  p := p.p
  eta := p.eta
  beta i := (F i).prob
  theta i := (G i).prob
  L := (Chart.forward h C).lifted F
  R := (C.lifted G).bar

variable (h : Supported V) (C : Chart (fixed h.adjoint) (sigma (adj V)) L)
    (p : C.Distribution) (F : (Chart.forward h C).Fibers) (G : C.Fibers)

theorem assembled_shared (i : L.Index) (a d : L.Row i) :
    (assemble h C p F G).shared i a d = (Chart.forward h C).unit i a d :=
  (Chart.forward h C).shared_unit F i a d

theorem assembled_read (B : Op Y) (i : L.Index) (a d : L.Row i) :
    (assemble h C p F G).read B i a d =
      trace (sigma (adj V) * (C.unit i d a * B)) / weight (sigma (adj V)) (C.P ⟨i,d⟩) := by
  rw [C.state_trace G h.source (expectation_state h.adjoint)]
  change (∑ c, (G i).prob.mass c *
    trace ((C.lifted G).bar.bar.unit ⟨i,d,c⟩ ⟨i,a,c⟩ * B)) = _
  rw [Frame.bar_bar]

theorem assembled_sigma : sigma (assemble h C p F G).kraus = sigma V := by
  rw [Blocks.sigma_eq]
  refine Eq.trans ?_ ((Chart.forward h C).state_diagonal F h.target (expectation_state h))
  apply congrArg ((Chart.forward h C).lifted F).diagonal
  funext u
  change p.p.mass u.1 * (p.eta u.1).mass u.2.1 * (F u.1).prob.mass u.2.2 = _
  rw [p.law, Chart.forward_weight]

theorem assembled_transfer (hs : IsProjection V) (B : Op Y) :
    applyK (assemble h C p F G).kraus B = applyK V B := by
  rw [Blocks.original_formula, assembled_sigma, ← gamma_phi h, Chart.forward_expansion h hs C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [assembled_shared, assembled_read]

end Corners
end Holant.Channel