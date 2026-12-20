import Holant.ResidueIntrinsicObservation

/-! Expectations on arbitrary bundles, including the empty bundle. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

omit [∀ i,Fintype (D i)] in
theorem restrict_entries (x y : Config D) :
    kron (select P s) x y =
      if (view D sᶜ).read x = (view D sᶜ).read y then ∏ i ∈ s,P i (x i) (y i) else 0 := by
  rw [kron,Matrix.of_apply]
  split
  next e =>
    refine (Finset.prod_subset (Finset.subset_univ s) (f := fun i => select P s i (x i) (y i)) ?_).symm.trans ?_
    · intro i _ hi
      have same := ((view D sᶜ).eq _ _).mp e i (by simpa using hi)
      rw [select,ite_eq_right hi,Matrix.one_apply,ite_eq_left same]
    · exact Finset.prod_congr rfl fun i hi => by rw [select,ite_eq_left hi]
  next e =>
    have no := mt ((view D sᶜ).eq x y).mpr e
    push Not at no
    obtain ⟨i,hi,ne⟩ := no
    have out : i ∉ s := Finset.mem_compl.mp hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [select,out,ne])

theorem marginal (A : Bundle D s X) (Q : Op X)
    (atBundle : ∀ x y,Q (A.read x) (A.read y) = ∏ i ∈ s,P i (x i) (y i)) :
    star f ⬝ᵥ (kron (select P s) *ᵥ f) = test (reduced f A) Q := by
  let B := view D sᶜ
  let e := A.split B rfl
  have elem (x y : Config D) :
      kron (select P s) x y = if B.read x = B.read y then Q (A.read x) (A.read y) else 0 := by
    rw [restrict_entries,atBundle]
  simp only [dotProduct,Pi.star_apply,Matrix.mulVec,Finset.mul_sum,test_formula,
    reduced_entry f A B rfl,Finset.sum_mul]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm (f := fun a z => f (e.symm (a,z)) * star (f (e.symm (b,z))) * Q b a)]
  apply Finset.sum_congr rfl
  intro z _
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have split (c : X) (t : Slice D sᶜ) :
      A.read (e.symm (c,t)) = c ∧ B.read (e.symm (c,t)) = t := A.read_split B rfl _ _
  simp only [elem,(split _ _).1,(split _ _).2,ite_mul,zero_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem marginal_insert (hj : j ∉ s) :
    star f ⬝ᵥ (kron (select P (insert j s)) *ᵥ f) =
      test (reduced f ((view D s).add j hj)) (P j ⊗ₖ kron (fun i : s => P i)) := by
  apply marginal
  intro x y
  change P j (x j) (y j) * (∏ i : s,P i (x i) (y i)) = _
  rw [Finset.prod_insert hj]
  rw [← Finset.prod_attach s (fun i => P i (x i) (y i))]
  rfl

end Holant.Pauli.Change.Observation
