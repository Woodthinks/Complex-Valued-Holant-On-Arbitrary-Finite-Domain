import Holant.SharedFilter
import Holant.SharedFaithful
import Holant.SharedPolar

/-! Transporting an identity of shared vectors back to the original tensor. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]


variable [∀ i, DecidableEq (B i)] {R : ∀ i, Set (Op (B i))}
    {f : Config B → ℂ} {i : I} {c : ℂ} {M N : Op (B i)}

theorem filtered_faithful (hf : ∀ j, (reduced f (one B j)).PosDef)
    (hc : c ≠ 0) (hl : N * M = 1) (hr : M * N = 1) (j : I) :
    (reduced (filterMap (one B i) M c f) (one B j)).PosDef := by
  rw [slot_faithful]
  have hi := filter_injective (one B i) hc hl
  intro A T he
  dsimp only at he
  by_cases hj : i = j
  · subst j
    change slot _ A (c • slot _ M f) = slot _ T (c • slot _ M f) at he
    rw [slot_smul,slot_smul,← slot_mul,← slot_mul] at he
    have ha := (slot_faithful _ _).mp (hf i) (smul_right_injective _ hc he)
    have hb := congrArg (· * N) ha
    rwa [Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one,Matrix.mul_one] at hb
  have hd : Disjoint ({i} : Finset I) {j} := by simpa using hj
  rw [filter_other _ _ _ hd,filter_other _ _ _ hd] at he
  exact (slot_faithful _ _).mp (hf j) (hi he)

theorem shared_scalar (h1 : ∀ j, 1 ∈ R j)
    (hm : ∀ j, ∀ A ∈ R j, ∀ B ∈ R j, A * B ∈ R j)
    (hj : ∃ j, j ≠ i) : f ∈ Shared.shared (directions R f) i := by
  have he (j : I) : f ∈ directions R f j :=
    ⟨1,⟨tangent_one (h1 j) (hm j),Matrix.isHermitian_one,Commute.one_left _⟩,slot_one _ _⟩
  obtain ⟨j,hj⟩ := hj
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨he i,he j⟩)

theorem pull_log (hc : c ≠ 0) (hl : N * M = 1)
    (hz : ∀ Z, Commute Z (reduced (filterMap (one B i) M c f) (one B i)) → Commute Z M)
    (h : let y := filterMap (one B i) M c f
         slot (one B i) (supportedLog (reduced y (one B i))) y ∈
           Shared.shared (directions R y) i) :
    slot (one B i) (supportedLog (reduced (filterMap (one B i) M c f) (one B i))) f ∈
      Shared.shared (directions R f) i := by
  let H := filterMap (one B i) M c
  let A := reduced (H f) (one B i)
  have hd : A.PosSemidef := reduced_psd _ _
  have he : Commute (supportedLog A) M := hz _ (log_intertwine hd hd A rfl)
  have hi : Function.Injective H := filter_injective (one B i) hc hl
  obtain ⟨y,hy,hey⟩ := filter_shared (R := R) f i M c hi hz h
  rw [filter_local _ _ _ he] at hey
  exact hi hey ▸ hy

end Holant.Pauli.Change
