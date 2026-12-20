import Holant.MachineFibrePureCycles

/-! The line sweep detects the loaded register even when one of the
disjoint circles vanishes. Remove the circles before testing support. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open ClassicalSum Oracle

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p d a : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d a Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p}

def LoadLive (B : Fibre K) : Prop :=
  ∃ z : B.Marks,B.valid z ∧ (B.load z).value ≠ 0

theorem Placed.loadLive [DecidableEq L] {J : Type} [Fintype J] {b : ℕ}
    (F : Placed c θ hp) (N : F.A.register.Naming J d b)
    (live : (∑ u,Block.lines (some (F.block N)) u) ≠ 0) : B.LoadLive := by
  let bare := F.A.register.block N 1 one_ne_zero []
  have detect : Block.compute (some bare) ≠ 0 :=
    (Block.live_iff _).mpr ⟨live,fun _ h => (List.not_mem_nil h).elim⟩
  unfold bare at detect
  rw [Block.compute_correct,Register.block_scalar] at detect
  have nonzero := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp detect).1).2
  have read : F.A.register.value = algebraMap K L (B.load F.z).value :=
    F.src.equip_value θ hp F.valid F.chart F.fit
  exact ⟨F.z,F.hz,fun h => nonzero (read.trans (by rw [h,map_zero]))⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
