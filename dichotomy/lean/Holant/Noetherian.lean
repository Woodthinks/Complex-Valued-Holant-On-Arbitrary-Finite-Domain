import Holant.Criterion
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Uniform finite tests for the ordinary directed identities

A test records one actual ordered directed diagram, an ordering of each
boundary bundle and one entry of the marginal identity. The variables
record the tensor and its conjugate separately. Hilbert's basis theorem
selects a finite subset of these tests at fixed domain, uniformly in the
tensor. The construction is existential.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Directed

open Marginal

/-- The two copies of each coordinate represent the entry and its conjugate. -/
abbrev Variables (D : Type) := Bool × (Port → D)

abbrev Equations (D : Type) := MvPolynomial (Variables D) ℂ

variable {D : Type}

def coordinates (T : Four D) : Variables D → ℂ :=
  fun p => if p.1 then star (T p.2) else T p.2

variable [DecidableEq D]

def formalWeight (D : Type) [DecidableEq D] (flip : Bool) :
    (k : Site) → (Fin (arity k) → D) → Equations D
  | .tensor b, x => MvPolynomial.X (xor flip b, x ∘ order.symm)
  | .wire _, x => if x (0 : Fin 2) = x (1 : Fin 2) then 1 else 0

theorem eval_weight (T : Four D) (k : Site) (x : Fin (arity k) → D) :
    MvPolynomial.eval (coordinates T) (formalWeight D false k x) = weight T k x := by
  cases k with
  | tensor b => cases b <;> simp [formalWeight, coordinates, weight]
  | wire _ => simp [formalWeight, weight, apply_ite]

theorem eval_weight_star (T : Four D) (k : Site) (x : Fin (arity k) → D) :
    MvPolynomial.eval (coordinates T) (formalWeight D true k x) = star (weight T k x) := by
  cases k with
  | tensor b => cases b <;> simp [formalWeight, coordinates, weight]
  | wire _ => simp [formalWeight, weight, apply_ite]

variable [Fintype D]

section Outputs
variable {a b c : ℕ} {X Y Z : Type} (g : Test a b c)
  (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D))

def formalOutput (flip : Bool) (x : X) (y : Y) (z : Z) : Equations D :=
  g.graph.eval (formalWeight D flip) (Sum.elim (u x) (Sum.elim (v y) (w z)))

theorem eval_output (T : Four D) (x : X) (y : Y) (z : Z) :
    MvPolynomial.eval (coordinates T) (formalOutput g u v w false x y z) =
      output g T u v w x y z := by
  simp only [formalOutput, output, Wiring.eval, Wiring.term, map_sum, map_prod, eval_weight]

theorem eval_output_star (T : Four D) (x : X) (y : Y) (z : Z) :
    MvPolynomial.eval (coordinates T) (formalOutput g u v w true x y z) =
      star (output g T u v w x y z) := by
  simp only [formalOutput, output, Wiring.eval, Wiring.term, map_sum, map_prod, eval_weight_star,
    star_sum, star_prod]

variable [Fintype X] [Fintype Y] [Fintype Z]

def formalJoint (y : Y) (z : Z) (i : Y) (j : Z) : Equations D :=
  ∑ x, formalOutput g u v w false x y z * formalOutput g u v w true x i j

def formalFirst (y i : Y) : Equations D := ∑ z, formalJoint g u v w y z i z
def formalSecond (z j : Z) : Equations D := ∑ y, formalJoint g u v w y z y j

def obstruction (y : Y) (z : Z) (i : Y) (j : Z) : Equations D :=
  (∑ l, ∑ r, formalFirst g u v w y l * formalJoint g u v w l z i r * formalSecond g u v w r j) -
  (∑ l, ∑ r, formalSecond g u v w z r * formalJoint g u v w y r l j * formalFirst g u v w l i)

theorem eval_obstruction (T : Four D) (y : Y) (z : Z) (i : Y) (j : Z) :
    MvPolynomial.eval (coordinates T) (obstruction g u v w y z i j) =
      lhs (output g T u v w) y z i j - rhs (output g T u v w) y z i j := by
  simp only [obstruction, formalFirst, formalSecond, formalJoint, map_sub, map_sum, map_mul,
    eval_output, eval_output_star, lhs, rhs, first, second, joint]

end Outputs

/-- Package all data of a single ordinary marginal identity. The chosen
finite types and their equivalences are part of the test. -/
structure TestIndex (D : Type) where
  a : ℕ
  b : ℕ
  c : ℕ
  g : Test a b c
  X : Type
  Y : Type
  Z : Type
  fx : Fintype X
  fy : Fintype Y
  fz : Fintype Z
  u : X ≃ (Fin a → D)
  v : Y ≃ (Fin b → D)
  w : Z ≃ (Fin c → D)
  y : Y
  z : Z
  i : Y
  j : Z

namespace TestIndex

def equation (e : TestIndex D) : Equations D :=
  let _ := e.fx
  let _ := e.fy
  let _ := e.fz
  obstruction e.g e.u e.v e.w e.y e.z e.i e.j

def Checks (e : TestIndex D) (T : Four D) : Prop :=
  let _ := e.fx
  let _ := e.fy
  let _ := e.fz
  let U := output e.g T e.u e.v e.w
  lhs U e.y e.z e.i e.j = rhs U e.y e.z e.i e.j

theorem checks_iff (e : TestIndex D) (T : Four D) :
    e.Checks T ↔ MvPolynomial.eval (coordinates T) e.equation = 0 := by
  let _ := e.fx
  let _ := e.fy
  let _ := e.fz
  unfold equation Checks
  simp only [eval_obstruction, sub_eq_zero]

end TestIndex

theorem ordinary_iff_checks (T : Four D) :
    Ordinary T ↔ ∀ e : TestIndex D, e.Checks T := by
  constructor
  · intro h e
    let _ := e.fx
    let _ := e.fy
    let _ := e.fz
    exact h e.a e.b e.c e.g e.X e.Y e.Z e.u e.v e.w e.y e.z e.i e.j
  · intro h a b c g X Y Z fx fy fz u v w y z i j
    exact h ⟨a, b, c, g, X, Y, Z, fx, fy, fz, u, v, w, y, z, i, j⟩

/-- A finitely generated ideal admits a finite list of generators taken
from the original indexed family, even if indices repeat a polynomial. -/
theorem finite_zero_subfamily {I R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : I → R) :
    ∃ s : Finset I, ∀ h : R →+* ℂ, (∀ i, h (p i) = 0) ↔ ∀ i ∈ s, h (p i) = 0 := by
  classical
  have hf : (Submodule.span R (Set.range p)).FG := IsNoetherian.noetherian _
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  change Ideal.span (Set.range p) = Ideal.span (t : Set R) at he
  have hl (x : t) : ∃ i, p i = x.val := ht x.property
  choose q hq using hl
  refine ⟨t.attach.image q, ?_⟩
  intro h
  constructor
  · exact fun hall i _ => hall i
  · intro hs i
    have hker : Ideal.span (Set.range p) ≤ RingHom.ker h := by
      rw [he, Ideal.span_le]
      intro x hx
      let a : t := ⟨x, hx⟩
      have ha : q a ∈ t.attach.image q := Finset.mem_image.mpr ⟨a, t.mem_attach a, rfl⟩
      have hz := hs (q a) ha
      rw [hq a] at hz
      exact RingHom.mem_ker.mpr hz
    exact RingHom.mem_ker.mp (hker (Ideal.subset_span (Set.mem_range_self i)))

/-- A single finite family, independent of the entries of the four-tensor,
suffices for the entire ordinary test on the domain D. -/
theorem ordinary_finite (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset (TestIndex D), ∀ T : Four D, Ordinary T ↔ ∀ e ∈ s, e.Checks T := by
  obtain ⟨s, hs⟩ := finite_zero_subfamily (TestIndex.equation (D := D))
  refine ⟨s, ?_⟩
  intro T
  simp only [ordinary_iff_checks, TestIndex.checks_iff]
  exact hs (MvPolynomial.eval (coordinates T))

/-- A single size cutoff also works if every marginal entry of every
diagram up to that size is tested. -/
theorem ordinary_bounded (D : Type) [Fintype D] [DecidableEq D] :
    ∃ n : ℕ, ∀ T : Four D, Ordinary T ↔
      ∀ (a b c : ℕ) (g : Test a b c), g.vertices + g.edges + a + b + c ≤ n →
        ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
          (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D)),
          Pass (output g T u v w) := by
  obtain ⟨s, hs⟩ := ordinary_finite D
  let size := fun e : TestIndex D => e.g.vertices + e.g.edges + e.a + e.b + e.c
  refine ⟨s.sup size, ?_⟩
  intro T
  constructor
  · exact fun h a b c g _ => h a b c g
  · intro h
    apply (hs T).mpr
    intro e he
    let _ := e.fx
    let _ := e.fy
    let _ := e.fz
    have hle : size e ≤ s.sup size := Finset.le_sup (f := size) he
    exact h e.a e.b e.c e.g hle e.X e.Y e.Z e.u e.v e.w e.y e.z e.i e.j

/-- The same list suffices at every balanced representative of every base
tensor on the fixed domain. -/
theorem passesBase_finite (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset (TestIndex D), ∀ T : Four D,
      PassesBase T ↔ ∀ U ∈ closure (Gauge.orbit T), Balanced U → U ≠ 0 → ∀ e ∈ s, e.Checks U := by
  obtain ⟨s, hs⟩ := ordinary_finite D
  exact ⟨s, fun T => by simp only [PassesBase, hs]⟩

theorem failure_finite (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset (TestIndex D), ∀ F : Alphabet D, ¬ Passes F ↔
      ∃ (G : Gadget F) (U : Four D), U ∈ closure (Gauge.orbit G.eval) ∧ Balanced U ∧ U ≠ 0 ∧
        ∃ e ∈ s, ¬e.Checks U := by
  obtain ⟨s, hs⟩ := ordinary_finite D
  refine ⟨s, ?_⟩
  intro F
  simp only [failure_iff, hs, not_forall, exists_prop]

omit [Fintype D] [DecidableEq D] in
theorem coordinates_continuous (D : Type) :
    Continuous (coordinates (D := D)) := by
  apply continuous_pi
  rintro ⟨b, p⟩
  cases b
  · exact continuous_apply p
  · exact (continuous_apply p).star

/-- Closedness in the usual complex topology. The conjugate coordinates
are evaluated on the actual tensor. -/
theorem ordinary_closed (D : Type) [Fintype D] [DecidableEq D] :
    IsClosed {T : Four D | Ordinary T} := by
  have he : {T : Four D | Ordinary T} =
      ⋂ e : TestIndex D, {T : Four D | MvPolynomial.eval (coordinates T) e.equation = 0} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ordinary_iff_checks, TestIndex.checks_iff]
  rw [he]
  apply isClosed_iInter
  intro e
  exact isClosed_eq ((MvPolynomial.continuous_eval e.equation).comp
    (coordinates_continuous D)) continuous_const

theorem ordinary_of_mem_closure {S : Set (Four D)} {T : Four D}
    (h : ∀ U ∈ S, Ordinary U) (hT : T ∈ closure S) : Ordinary T :=
  closure_minimal (show S ⊆ {U : Four D | Ordinary U} from h) (ordinary_closed D) hT

end Holant.Directed
