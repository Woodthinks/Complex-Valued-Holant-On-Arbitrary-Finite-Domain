import Holant.ChannelSelector
import Holant.ChannelGram

/-!
# The crossing alternative for a weighted channel

The equality operator for central sectors is obtained in the cone by three
power closures and a reshuffling. Reversing one sector gives control on
the conjugate wire. The resulting nonnegative classical matrices converge
to a positive diagonal table. Thus each persistent nonzero off-diagonal
corner yields a strict graph on a selectable support.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Corners Filter Topology

def reverseLast (M : Op (X × Y)) : Op (X × Y) :=
  Matrix.of fun p q => M (p.1,q.2) (q.1,p.2)

omit [DecidableEq I] in
theorem reverse_control (F : I → Op X) (P : I → Op Y) :
    reverseLast (control F P) = control F (fun i => (P i)ᵀ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [reverseLast,control,Matrix.of_apply,Matrix.sum_apply,Matrix.kronecker_apply,
    Matrix.transpose_apply]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
variable {V : K → Matrix X Y ℂ} {h : Supported V} {L : Labels} {u : Mixing.Tag β X}

/-- The input has been reduced to its active one-wire supports.
The tag u denotes the reverse orientation of a. -/
structure Loop (Γ : Mixing.TypedReturns β) (a u : Mixing.Tag β X)
    (V : K → Matrix X Y ℂ) : Prop where
  closed : Γ.Closed
  turn : ∀ M ∈ Γ.gates (a.pair u), shuffle M ∈ Γ.gates (a.pair a)
  reverse : ∀ M ∈ Γ.gates (a.pair a), reverseLast M ∈ Γ.gates (a.pair u)
  channel : matrixAt pack (linear V) ∈ Γ.gates (a.pair u)

variable (C : Chart (fixed h) (sigma V) L)

theorem central_resolution : Resolution C.central :=
  ⟨C.central_star,fun i => (C.central_projection i).idem,
    fun _ _ ne => C.central_disjoint ne,C.central_ne,C.central_total⟩

include C in
theorem central_nonempty (hf : ¬ IsProjection V) : Nonempty L.Index := by
  rcases C.alternatives hf with ⟨i,_⟩ | ⟨i,_⟩ <;> exact ⟨i⟩

variable (d : Loop Γ a u V)

include d

theorem Loop.power_mem (n : ℕ) :
    matrixAt pack (linear V ^ n) ∈ Γ.gates (a.pair u) := by
  rw [matrixAt_powers]
  induction n with
  | zero => rw [pow_zero]; exact Γ.one
  | succ n ih => rw [pow_succ]; exact Γ.mul _ ih _ d.channel

theorem Loop.register : RegisterWire Γ a C.central := by
  have he : matrixAt pack (expectation h) ∈ Γ.gates (a.pair u) :=
    Mixing.TypedReturns.Closed.hull_powers d.closed d.channel (expectation_hull h)
  have ho : C.orthogonal ∈ Γ.gates (a.pair u) :=
    Mixing.TypedReturns.Closed.hull_powers d.closed
      (Γ.mul _ he _ (Γ.adj _ he)) C.orthogonal_hull
  have ht := d.turn _ ho
  exact ⟨d.closed,central_resolution C,
    Mixing.TypedReturns.Closed.hull_powers d.closed (Γ.mul _ ht _ ht) C.equalLabels_hull⟩

theorem Loop.score_mem (n : ℕ) :
    (C.classicalMatrix n).map Complex.ofReal ∈ (d.register C).supply.gates := by
  have hq := (d.register C).equality
  have hq' := d.reverse _ hq
  rw [reverse_control] at hq'
  have hS := (d.register C).sample_mem hq hq' (d.power_mem n)
  have he : (C.classicalMatrix n).map Complex.ofReal = Matrix.of (fun i j =>
      trace ((matrixAt pack (linear V ^ n))ᴴ * (C.central i ⊗ₖ (C.central j)ᵀ) *
        matrixAt pack (linear V ^ n))) := by
    ext i j
    exact (edge_score (C.central_projection i) (C.central_projection j) (linear V ^ n)).symm
  rw [he]
  exact hS

omit d in
theorem score_eventually_positive :
    ∀ᶠ n in atTop, ((C.classicalMatrix n).map Complex.ofReal).PosDef := by
  choose w hw ht using C.limit_diag
  have he : Tendsto (fun n => (C.classicalMatrix n).map Complex.ofReal) atTop
      (𝓝 (diagonal (fun i => (w i : ℂ)))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simpa only [Function.comp_def,diagonal_apply_eq,Matrix.map_apply] using (Complex.continuous_ofReal.tendsto _).comp
        (ht i)
    · simpa only [Function.comp_def,diagonal_apply_ne _ hij,Matrix.map_apply,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp (C.vanishing_corner hij)
  apply eventual_posDef he _ (Matrix.posDef_diagonal_iff.mpr (fun i => Complex.pos_iff.mpr ⟨hw i,rfl⟩))
  intro n
  rw [Matrix.IsHermitian]
  ext i j
  simp only [conjTranspose_apply,map_apply,Complex.star_def,Complex.conj_ofReal,
    C.classical_symmetric n i j]

theorem Loop.no_cross (hs : Separated (d.register C).supply) : ¬ C.Crosses := by
  rintro ⟨i,j,hij,B,hB⟩
  obtain ⟨n,hn⟩ := (score_eventually_positive C).exists
  have hg : Good (d.register C).supply ((C.classicalMatrix n).map Complex.ofReal) :=
    ⟨d.score_mem C n,hn,fun i j => Complex.nonneg_iff.mpr ⟨score_nonneg _ _ _,rfl⟩⟩
  exact hij (hs _ _ ⟨_,hg,Complex.ofReal_ne_zero.mpr (C.positive_corner i j B hB n).ne'⟩)

theorem Loop.classical (K₀ : Type) [Field K₀] [CharZero K₀] [Algebra K₀ ℂ]
    [FiniteDimensional ℚ K₀] {R : Submonoid (Op (X × X))} (ho : Over K₀ (R : Set (Op (X × X))))
    (hd : Displays R Γ (a.pair a)) (hf : ¬ IsProjection V) :
    BlockGraph R C.central ∨ (Selectable R C.equalLabels ∧ ∃ i, C.Transient i) := by
  have : Nonempty L.Index := central_nonempty C hf
  rcases (d.register C).dichotomy K₀ ho hd with hg | ⟨hs,hp⟩
  · exact Or.inl hg
  · exact Or.inr ⟨hp,(C.alternatives hf).resolve_left (d.no_cross C hs)⟩

end Holant.Channel.Register