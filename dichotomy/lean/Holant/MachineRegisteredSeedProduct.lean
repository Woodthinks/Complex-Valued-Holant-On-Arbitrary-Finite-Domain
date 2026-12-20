import Holant.MachineFibreSeedDetector

/-! Changes of projective representatives multiply a product action
by the product of its scales. A single scale over the smaller field
then restores literal equality of the action vectors. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {J Ω : Type} [Field J] [Field Ω] (θ : J →+* Ω)

theorem common_scale {Y : Type} {v w : Y → J} {z : Y → Ω}
    {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : θ ∘ v = a • z) (hw : θ ∘ w = b • z) :
    ∃ c : J,c ≠ 0 ∧ c • v = w := by
  have first (x) : θ (v x) = a * z x := congrFun hv x
  have second (x) : θ (w x) = b * z x := congrFun hw x
  by_cases zero : z = 0
  · refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul]
    exact funext fun y => θ.injective (by rw [first,second,zero,Pi.zero_apply,mul_zero,mul_zero])
  obtain ⟨x,nz⟩ := Function.ne_iff.mp zero
  have l : v x ≠ 0 := by
    intro eq
    exact mul_ne_zero ha nz ((first x).symm.trans (by rw [eq,map_zero]))
  have r : w x ≠ 0 := by
    intro eq
    exact mul_ne_zero hb nz ((second x).symm.trans (by rw [eq,map_zero]))
  refine ⟨w x / v x,div_ne_zero r l,?_⟩
  funext y
  change w x / v x * v y = w y
  rw [div_mul_eq_mul_div,div_eq_iff l]
  apply θ.injective
  rw [map_mul,map_mul,first,first,second,second]
  ac_rfl

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  (f : (∀ i,D i) → J) (j : I)

omit [∀ i,DecidableEq (D i)] in
theorem product_scale (C : ∀ i,Matrix (D i) (D i) J)
    (B : ∀ i,Matrix (D i) (D i) Ω) (a : I → Ω)
    (scale : ∀ i,(C i).map θ = a i • B i) :
    θ ∘ (Weyl.kron C *ᵥ f) = (∏ i,a i) • (Weyl.kron B *ᵥ (θ ∘ f)) := by
  funext z
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Weyl.kron,Matrix.of_apply,
    Pi.smul_apply,smul_eq_mul,map_sum,map_mul,map_prod,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have entry (i) : θ (C i (z i) (y i)) = a i * (B i (z i) (y i)) :=
    congrArg (fun M : Matrix (D i) (D i) Ω => M (z i) (y i)) (scale i)
  simp only [entry,Finset.prod_mul_distrib,mul_assoc]

omit [∀ i,DecidableEq (D i)] in
theorem product_lift (B : ∀ i,Matrix (D i) (D i) J) :
    θ ∘ (Weyl.kron B *ᵥ f) =
      Weyl.kron (fun i => (B i).map θ) *ᵥ (θ ∘ f) := by
  simpa only [Finset.prod_const_one,one_smul] using
    product_scale θ f B (fun i => (B i).map θ) (fun _ => 1) (fun _ => (one_smul _ _).symm)

theorem single_scale {A : Matrix (D j) (D j) Ω} {C : Matrix (D j) (D j) J}
    {a : Ω} (scale : C.map θ = a • A) :
    θ ∘ (Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) J)) j C) *ᵥ f) =
      a • (Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) Ω)) j A) *ᵥ (θ ∘ f)) := by
  let z := fun i => if i = j then a else 1
  have one : (∏ i,z i) = a := by simp [z]
  refine (product_scale θ f _ (Function.update (fun i => (1 : Matrix (D i) (D i) Ω)) j A)
    z ?_).trans (by rw [one])
  intro i
  by_cases h : i = j
  · subst i
    simpa only [z,ite_eq_left rfl,Function.update_self] using scale
  · simp only [z,ite_eq_right h,Function.update_of_ne h,one_smul]
    exact map_one (θ.mapMatrix (m := D i))

theorem single_lift (A : Matrix (D j) (D j) J) :
    θ ∘ (Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) J)) j A) *ᵥ f) =
      Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) Ω)) j (A.map θ)) *ᵥ (θ ∘ f) := by
  simpa only [one_smul] using single_scale θ f j (A := A.map θ) (C := A) (a := 1) (one_smul _ _).symm

theorem single_smul (A : Matrix (D j) (D j) J) (a : J) :
    Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) J)) j (a • A)) *ᵥ f =
      a • (Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) J)) j A) *ᵥ f) :=
  single_scale (RingHom.id J) f j (C := a • A) (a := a) (A := A) rfl

end Holant.Oracle.Chart.Seed
