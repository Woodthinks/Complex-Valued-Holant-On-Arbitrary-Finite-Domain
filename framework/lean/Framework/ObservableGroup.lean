import Framework.ScalarShadow

/-! Finite projective groups survive passage to the trace quotient, even when the ambient algebra has singular directions and nonzero radical. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Visible
open Matrix Structure

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable (A : Subalgebra ℂ (Matrix D D ℂ)) {X Y : Matrix D D ℂ}
variable (S : Submonoid (Matrix D D ℂ)) (u : ∀ x ∈ S, IsUnit x)
variable (small : (scalarOrbit '' (S : Set (Matrix D D ℂ))).Finite)
variable (inc : ∀ x ∈ S, x ∈ A)

include inc small u in
theorem faith (ax : X ∈ S) (ay : Y ∈ S) {c : ℂ} (hc : c ≠ 0)
    (t : ∀ z ∈ A, trace ((X-c • Y)*z)=0) : X=c • Y := by
  obtain ⟨n,h,b,l,e⟩ := Projective.order_of_finite S u small ay
  let W := Y^(n-1)
  have a : W ∈ S := S.pow_mem ay _
  have g : Y*W=b • 1 := by
    unfold W
    rw [← pow_succ',Nat.sub_add_cancel h,e]
  have p := S.mul_mem ax a
  have k := Projective.order_of_finite S u small p
  apply (u _ a).mul_left_inj.mp
  rw [Matrix.smul_mul,g,smul_smul]
  apply periodic_scalar k (mul_ne_zero hc l)
  apply moments
  intro j
  have w := t _ (inc _ (S.mul_mem a (S.pow_mem p j)))
  rwa [← mul_assoc,sub_mul,Matrix.smul_mul,g,smul_smul] at w

include inc small u in
theorem projective_faith (ax : X ∈ S) (ay : Y ∈ S) :
    (∃ c : ℂ, c ≠ 0 ∧ X - c • Y ∈ radical A.toSubmodule) ↔ X ∈ scalarOrbit Y := by
  constructor
  · rintro ⟨c,h,v⟩
    exact ⟨c,h,(faith A S u small inc ax ay h v.2).symm⟩
  rintro ⟨c,h,rfl⟩
  exact ⟨c,h,by rw [sub_self];exact Submodule.zero_mem _⟩

omit [Nonempty D] in
theorem faithful_zero (h : radical A.toSubmodule=⊥) :
    (∃ c : ℂ, c ≠ 0 ∧ X - c • Y ∈ radical A.toSubmodule) ↔ X ∈ scalarOrbit Y := by
  simp only [h,Submodule.mem_bot,sub_eq_zero,scalarOrbit,Set.mem_ofPred_eq,eq_comm]

end Holant.Framework.Visible
