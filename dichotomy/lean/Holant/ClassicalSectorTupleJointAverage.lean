import Holant.ClassicalFiberAverage
import Holant.ClassicalBlocksValue

/-! All physical slots are decoded at once. The unselected sector
components form one common spectator fiber, independently of the
selected line labels. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open ClassicalSum
open scoped Classical

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {L : I → K → Type} [∀ i k,Fintype (L i k)] (tag : I → K)

abbrev Compact := ∀ i,L i (tag i)
abbrev Full := ∀ i k,L i k
abbrev Spectator := ∀ i,∀ j : {j : K // j ≠ tag i},L i j.val

def select (row : Full (L := L)) : Compact (L := L) tag :=
  fun i => row i (tag i)

def canonical (default : Full (L := L)) (row : Compact (L := L) tag) : Full (L := L) :=
  fun i => Function.update (default i) (tag i) (row i)

omit [Fintype I] [Fintype K] [(i : I) → (k : K) → Fintype (L i k)] in
theorem select_canonical (default : Full (L := L)) (row : Compact (L := L) tag) :
    select tag (canonical tag default row) = row := by
  funext i
  simp [select,canonical]

omit [Fintype I] [Fintype K] [(i : I) → (k : K) → Fintype (L i k)] in
theorem canonical_injective (default : Full (L := L)) :
    Function.Injective (canonical tag default) :=
  Function.LeftInverse.injective (select_canonical tag default)

def split : Full (L := L) ≃ Compact (L := L) tag × Spectator (L := L) tag where
  toFun row := (select tag row,fun i j => row i j.val)
  invFun p i := (Equiv.piSplitAt (tag i) (L i)).symm (p.1 i,p.2 i)
  left_inv row := by
    funext i
    exact (Equiv.piSplitAt (tag i) (L i)).symm_apply_apply (row i)
  right_inv p := by
    apply Prod.ext
    · funext i
      have e := (Equiv.piSplitAt (tag i) (L i)).apply_symm_apply (p.1 i,p.2 i)
      exact congrArg Prod.fst e
    · funext i j
      have e := (Equiv.piSplitAt (tag i) (L i)).apply_symm_apply (p.1 i,p.2 i)
      exact congrFun (congrArg Prod.snd e) j

variable {F : Type} [Field F]

theorem spectator_card_unit {p : ℕ} [CharP F p]
    (positive : ∀ i j,0 < Fintype.card (L i j))
    (small : ∀ i j,Fintype.card (L i j) < p) :
    (Fintype.card (Spectator (L := L) tag) : F) ≠ 0 := by
  rw [Fintype.card_pi,Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Fintype.card_pi,Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact card_cast_ne_zero_of_lt (L := L i) j.val (positive i j.val) (small i j.val)

theorem sum_joint_average (weight : Compact (L := L) tag → F)
    (unit : (Fintype.card (Spectator (L := L) tag) : F) ≠ 0) :
    (∑ row : Full (L := L),
      (Fintype.card (Spectator (L := L) tag) : F)⁻¹ * weight (select tag row)) =
      ∑ row,weight row := by
  let n : F := (Fintype.card (Spectator (L := L) tag) : F)
  calc
    _ = ∑ p : Compact (L := L) tag × Spectator (L := L) tag,n⁻¹ * weight p.1 :=
      (split tag).sum_comp (fun p => n⁻¹ * weight p.1)
    _ = ∑ row : Compact (L := L) tag,n * (n⁻¹ * weight row) := by
      rw [Fintype.sum_prod_type]
      simp [n,nsmul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro row _
      rw [← mul_assoc,mul_inv_cancel₀ unit,one_mul]

theorem joint_average_detects_block [DecidableEq F] {d b : ℕ}
    (block : Option (Block (Compact (L := L) tag) F d b))
    (unit : (Fintype.card (Spectator (L := L) tag) : F) ≠ 0) :
    (∑ row : Full (L := L),
      (Fintype.card (Spectator (L := L) tag) : F)⁻¹ * Block.lines block (select tag row)) ≠ 0 ↔
      (∑ row,Block.lines block row) ≠ 0 := by
  rw [sum_joint_average tag (Block.lines block) unit]

end Holant.Pauli.Display.SectorTuple
