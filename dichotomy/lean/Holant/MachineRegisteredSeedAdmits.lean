import Holant.MachineRegisteredSeedProduct

/-! The full transport test goes up under field embeddings. Scalar
matrices reflect along an embedding, also after projective rescaling. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {J Ω E : Type} [Field J] [Field Ω] (θ : J →+* Ω)

theorem matrix_map_ne {A : Matrix E E J} (h : A ≠ 0) : A.map θ ≠ 0 := by
  intro zero
  apply h
  exact Matrix.ext fun i j => θ.injective (by
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun M : Matrix E E Ω => M i j) zero)

theorem nonscalar_lift [DecidableEq E] [Nonempty E] {A : Matrix E E J}
    (ns : ∀ c : J,A ≠ c • (1 : Matrix E E J)) :
    ∀ b : Ω,A.map θ ≠ b • (1 : Matrix E E Ω) := by
  intro b h
  let z := Classical.arbitrary E
  have hb : θ (A z z) = b := by
    have diagonal := congrArg (fun M : Matrix E E Ω => M z z) h
    simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] using diagonal
  apply ns (A z z)
  ext i j
  apply θ.injective
  have entry := congrArg (fun M : Matrix E E Ω => M i j) h
  by_cases e : i = j <;>
    simpa only [Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,smul_eq_mul,e,
      ite_true,ite_false,mul_one,mul_zero,map_zero,hb] using entry

theorem nonscalar_down [DecidableEq E] {A : Matrix E E Ω} {U : Matrix E E J}
    {c : Ω} (nz : c ≠ 0) (scale : U.map θ = c • A)
    (ns : ∀ b : Ω,A ≠ b • (1 : Matrix E E Ω)) :
    ∀ a : J,U ≠ a • (1 : Matrix E E J) := by
  intro a eq
  have lift : U.map θ = θ a • (1 : Matrix E E Ω) := by
    rw [eq]
    ext i j
    by_cases e : i = j <;> simp [e]
  apply ns (c⁻¹ * θ a)
  rw [← smul_smul,← lift,scale,smul_smul,inv_mul_cancel₀ nz,one_smul]

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  (f : (∀ i,D i) → J) (j : I)

theorem transported_lift {s : Finset I} {A : Matrix (D j) (D j) J}
    (h : Transported f j s A) : Transported (θ ∘ f) j s (A.map θ) := by
  obtain ⟨nz,B,off,moves⟩ := h
  refine ⟨matrix_map_ne θ nz,fun i => (B i).map θ,?_,?_⟩
  · intro i hi
    change (B i).map θ = 1
    rw [off i hi]
    exact map_one (θ.mapMatrix (m := D i))
  · rw [← single_lift,← product_lift,moves]

theorem minimal_inside (free : I → Prop) (s : Finset I)
    (away : ∀ i,i ∈ s → i ≠ j ∧ free i)
    (h : Admits f j s) : ∃ t,t ⊆ s ∧ Minimal f j free t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : ∀ t,t ⊂ s → ¬ Admits f j t
    · exact ⟨s,Finset.Subset.refl _,away,h,small⟩
    push Not at small
    obtain ⟨u,proper,found⟩ := small
    obtain ⟨t,sub,hit⟩ := ih u proper (fun i hi => away i (proper.1 hi)) found
    exact ⟨t,sub.trans proper.1,hit⟩

variable [∀ i,Nonempty (D i)]

theorem admissible_lift {s : Finset I} (h : Admits f j s) : Admits (θ ∘ f) j s := by
  obtain ⟨A,move,ns⟩ := h
  exact ⟨A.map θ,transported_lift θ f j move,nonscalar_lift θ ns⟩

theorem admissible_dimension {s : Finset I} (h : Admits f j s) : 1 < Fintype.card (D j) := by
  obtain ⟨A,_,ns⟩ := h
  by_contra! small
  let _ : Subsingleton (D j) := Fintype.card_le_one_iff_subsingleton.mp small
  let i := Classical.arbitrary (D j)
  apply ns (A i i)
  ext x y
  rw [Subsingleton.elim x i,Subsingleton.elim y i,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one]

end Holant.Oracle.Chart.Seed
