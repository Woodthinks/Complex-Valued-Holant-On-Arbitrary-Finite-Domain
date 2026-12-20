import Holant.ResidueIntrinsicTensor

/-! Product expansion restricted to a set of letters.  No basis
choice is made on the inactive positions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}


variable (id₀ : ∀ i,J i) (U : ∀ i,J i → EndAt D k i)

def Allowed (s : Finset I) (i : I) := {a : J i // i ∉ s → a = id₀ i}

instance allowedFinite (s : Finset I) (i : I) : Fintype (Allowed id₀ s i) := by
  unfold Allowed
  infer_instance

abbrev Choice (s : Finset I) := ∀ i,Allowed id₀ s i

def supply (w : Choice id₀ s) : ∀ i,EndAt D k i := fun i => U i (w i).val

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → Fintype (J i)] in
theorem supply_else (unit : ∀ i,U i (id₀ i) = 1) (w : Choice id₀ s) (i : I) (off : i ∉ s) :
    supply id₀ U w i = 1 := by rw [supply,(w i).property off,unit]

omit [Fintype I] [(i : I) → Fintype (D i)] in
theorem local_span (unit : ∀ i,U i (id₀ i) = 1)
    (span : ∀ i ∈ s,∀ a : EndAt D k i,∃ r : J i → k,a = ∑ u,r u • U i u)
    (B : ∀ i,EndAt D k i) (away : ∀ i,i ∉ s → B i = 1) (i : I) :
    ∃ r : Allowed id₀ s i → k,B i = ∑ u,r u • U i u.val := by
  by_cases hi : i ∈ s
  · obtain ⟨r,eq⟩ := span i hi (B i)
    let e : Allowed id₀ s i ≃ J i := ⟨Subtype.val,fun a => ⟨a,fun n => (n hi).elim⟩,
      fun _ => rfl,fun _ => rfl⟩
    exact ⟨fun u => r u.val,eq.trans (e.sum_comp (fun a => r a • U i a)).symm⟩
  · let a : Allowed id₀ s i := ⟨id₀ i,fun _ => rfl⟩
    refine ⟨fun u => if u = a then 1 else 0,?_⟩
    rw [Finset.sum_eq_single a]
    · change B i = (if a = a then (1 : k) else 0) • U i (id₀ i)
      rw [ite_eq_left rfl,one_smul,unit,away i hi]
    · intro u _ ne
      simp [ne]
    simp

omit [(i : I) → Fintype (D i)] in
theorem word_span (unit : ∀ i,U i (id₀ i) = 1)
    (span : ∀ i ∈ s,∀ a : EndAt D k i,∃ r : J i → k,a = ∑ u,r u • U i u)
    (B : ∀ i,EndAt D k i) (away : ∀ i,i ∉ s → B i = 1) :
    ∃ r : Choice id₀ s → k,Weyl.kron B = ∑ w,r w • Weyl.kron (supply id₀ U w) := by
  choose r eq using local_span id₀ U unit span B away
  refine ⟨fun w => ∏ i,r i (w i),?_⟩
  ext x y
  simp only [Weyl.kron,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,supply]
  simp only [eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.prod_sum,Finset.prod_mul_distrib]

end Holant.Oracle.Chart.Intrinsic
