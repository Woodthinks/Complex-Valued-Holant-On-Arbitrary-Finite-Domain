import Holant.MachineTerminalSlotUnitExtension

/-! All sector-specific slot units can be combined into one ambient
unit, since the masks of distinct sectors have disjoint images. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Descent Oracle.Chart.Weyl
open scoped Classical

theorem sigma_sector_disjoint {J D : Type} {A : J → Type}
    (e : (Σ j,A j) ↪ D) (j k : J) (different : j ≠ k) (x : A j) (y : A k) :
    e ⟨j,x⟩ ≠ e ⟨k,y⟩ := by
  intro equal
  exact different (congrArg Sigma.fst (e.injective equal))

variable {J D R : Type} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [CommRing R]
  {I : J → Type} [∀ j,Fintype (I j)] [∀ j,DecidableEq (I j)]
  {A : ∀ j,I j → Type} [∀ j i,Fintype (A j i)] [∀ j i,Nonempty (A j i)]
  (e : ∀ j,JointFrame.Word (A j) ↪ D) (axis : ∀ j,I j) (u : ∀ j,A j (axis j) → Rˣ)

/-- The sectorwise extensions use one off their own mask. -/
def sectorUnitFamily (x : D) : Rˣ := ∏ j,slotUnitExtension (e j) (axis j) (u j) x

omit [DecidableEq J] [Fintype D] [∀ (j : J) (i : I j), Nonempty (A j i)] in
theorem sectorUnitFamily_at
    (disjoint : ∀ j k,j ≠ k → ∀ x y,e j x ≠ e k y)
    (j : J) (w : JointFrame.Word (A j)) :
    sectorUnitFamily e axis u (e j w) = u j (w (axis j)) := by
  unfold sectorUnitFamily
  rw [Finset.prod_eq_single j]
  · exact slotUnitExtension_at (e j) (axis j) (u j) w
  · intro k hk different
    have absent : ¬∃ v,e k v = e j w := by
      rintro ⟨v,hv⟩
      exact disjoint k j different v w hv
    simp [slotUnitExtension,absent]
  · simp

end Holant.Oracle.Chart.Transfer
