import Holant.ClassicalRouteLoopForms
import Holant.ChannelFlagLink

/-! Mark-preserving frames at a base vertex can be carried through
rectangular unitary paths. The resulting reindexed transition equals
the corresponding base-coordinate return. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli.Slot.Toral

open Matrix Holant.Channel
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] {M : Matrix X Y ℂ}

theorem Proportional.normalize_both (h : Proportional M) :
    ∃ c : ℂ,c ≠ 0 ∧ (c • M)ᴴ * (c • M) = 1 ∧ (c • M) * (c • M)ᴴ = 1 := by
  obtain ⟨c,hc,eq⟩ := h.normalize_left
  obtain ⟨a,_,hl,hr⟩ := h
  have ec : (star c*c*a : ℂ) = 1 := by
    have ecs := eq
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hr,smul_smul,smul_smul] at ecs
    exact smul_left_injective ℂ (one_ne_zero : (1 : Channel.Op Y) ≠ 0)
      (ecs.trans (one_smul ℂ (1 : Channel.Op Y)).symm)
  refine ⟨c,hc,eq,?_⟩
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hl,smul_smul,smul_smul,
    mul_comm c (star c),ec,one_smul]

end Holant.Pauli.Slot.Toral

namespace Holant.Pauli.FiniteForm

open Matrix Holant.Channel Gauge
open scoped Classical

variable {X Y Z D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

def transportFrame (U : Rot X) (A : Matrix X Y ℂ) (hA : Aᴴ * A = 1) (k : Y ≃ X) : Rot Y :=
  ⟨(U.val*A).submatrix k id,Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ _ k _,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,rot_left,Matrix.one_mul,hA]
    exact Matrix.submatrix_one_equiv (Equiv.refl Y))⟩

theorem transportFrame_preserves {U : Rot X} {A : Matrix X Y ℂ} (hA : Aᴴ * A = 1) {k : Y ≃ X}
    {u : X → D} {v : Y → D} (hu : Preserves u U.val) (hmark : Slot.Toral.Matches u v A)
    (hk : ∀ i, A (k i) i ≠ 0) : Preserves v (transportFrame U A hA k).val := by
  intro i j he
  by_contra! hh
  change (U.val*A) (k i) j ≠ 0 at hh
  rw [Matrix.mul_apply] at hh
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have et : u (k i) = u l := by
    by_contra h
    exact (left_ne_zero_of_mul hl) (hu _ _ h)
  exact he ((hmark (k i) l i j (hk i) (right_ne_zero_of_mul hl)).mp et)

theorem transportFrame_transition (U : Rot X) (A : Matrix X Y ℂ) (B : Matrix X Z ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (k : Y ≃ X) (l : Z ≃ X) (T : Matrix Y Z ℂ) :
    (transportFrame U A hA k).val * T * (transportFrame U B hB l).valᴴ =
      (U.val * (A*T*Bᴴ) * U.valᴴ).submatrix k l := by
  rw [show (transportFrame U B hB l).valᴴ = (U.val*B)ᴴ.submatrix id l from Matrix.conjTranspose_submatrix _ _ _]
  change (U.val*A).submatrix k (Equiv.refl Y) * T.submatrix (Equiv.refl Y) (Equiv.refl Z) *
    (U.val*B)ᴴ.submatrix (Equiv.refl Z) l = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Holant.Pauli.FiniteForm
