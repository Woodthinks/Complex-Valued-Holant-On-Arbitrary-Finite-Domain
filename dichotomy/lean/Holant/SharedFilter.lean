import Holant.SharedShift

/-! Change of a ket by a single invertible local map. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]


variable (A : Bundle B s X) (f : Config B → ℂ)

def filterMap (M : Op X) (c : ℂ) : (Config B → ℂ) →ₗ[ℝ] (Config B → ℂ) where
  toFun z := c • slot A M z
  map_add' y z := by
    funext a
    simp [slot,mul_add,sum_add_distrib]
  map_smul' r z := by
    simp only [RingHom.id_apply,← Complex.coe_smul,slot_smul,smul_comm c]

theorem filter_injective [DecidableEq X] {M N : Op X} {c : ℂ}
    (hc : c ≠ 0) (h : N * M = 1) : Function.Injective (filterMap A M c) := by
  intro f g e
  change c • slot A M f = c • slot A M g at e
  have he := congrArg (slot A N) (smul_right_injective _ hc e)
  rwa [← slot_mul,← slot_mul,h,slot_one,slot_one] at he

theorem filter_local (c : ℂ) {M R : Op X} (he : Commute R M) :
    slot A R (filterMap A M c f) = filterMap A M c (slot A R f) := by
  change slot A R (c • slot A M f) = c • slot A M (slot A R f)
  rw [slot_smul,← slot_mul,← slot_mul,he.eq]

omit [Fintype Y] in
theorem filter_other (J : Bundle B t Y) (h : Disjoint s t) (c : ℂ) (M : Op X) (R : Op Y) :
    slot J R (filterMap A M c f) = filterMap A M c (slot J R f) := by
  change slot J R (c • slot A M f) = c • slot A M (slot J R f)
  rw [slot_smul,slot_commute A J f h]

variable [∀ i, DecidableEq (B i)] {R : ∀ i, Set (Op (B i))}

theorem filter_shared (i : I) (M : Op (B i)) (c : ℂ)
    (hi : Function.Injective (filterMap (one B i) M c))
    (hc : ∀ Z, Commute Z (reduced (filterMap (one B i) M c f) (one B i)) → Commute Z M) :
    Shared.shared (directions R (filterMap (one B i) M c f)) i ≤
      (Shared.shared (directions R f) i).map (filterMap (one B i) M c) := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj y hy
  obtain ⟨Z,⟨hz,hzh,hzc⟩,he⟩ := (directions_iff _).mp hy.1
  obtain ⟨T,⟨ht,hth,_⟩,hd⟩ := (directions_iff _).mp hy.2
  have h : Disjoint ({i} : Finset I) {j} := by simpa using hj.symm
  rw [filter_local _ _ _ (hc _ hzc)] at he
  rw [filter_other _ _ _ h] at hd
  have heq := hi (he.trans hd.symm)
  refine ⟨_,?_,he⟩
  apply Submodule.mem_iSup_of_mem j
  apply Submodule.mem_iSup_of_mem hj
  exact ⟨⟨Z,⟨hz,hzh,slot_central _ _ f h hzh hth heq⟩,rfl⟩,
    ⟨T,⟨ht,hth,slot_central _ _ f h.symm hth hzh heq.symm⟩,heq.symm⟩⟩

end Holant.Pauli.Change
