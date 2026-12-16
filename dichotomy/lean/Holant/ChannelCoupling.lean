import Holant.ChannelPlacement

/-!
# Contraction over a common wire

Taking one shared wire between two interactions gives another
infinitesimal operation. The scalar normalization is made only inside
the tangent calculation. All ordinary returns use an unnormalized trace.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [Fintype Y]

def overlap (Y : Type) [Fintype Y] :
    Op ((X × Y) × (X × Y)) →ₗ[ℂ] Op (X × X) where
  toFun M := (Fintype.card Y : ℂ)⁻¹ • Matrix.of fun a b =>
    ∑ i, ∑ j, M ((a.1,i),(a.2,j)) ((b.1,j),(b.2,i))
  map_add' M N := by
    ext i j
    simp [Finset.sum_add_distrib,mul_add]
  map_smul' c M := by
    ext i j
    simp [← Finset.mul_sum,mul_left_comm]

omit [Fintype X] in
theorem overlap_pair (A B : Op (X × Y)) :
    overlap Y (A ⊗ₖ B) =
      (Fintype.card Y : ℂ)⁻¹ • ∑ i, ∑ j, block A i j ⊗ₖ block B j i := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [overlap,Matrix.sum_apply,block]

variable [DecidableEq X] [DecidableEq Y]

omit [Fintype X] in
theorem overlap_id (A : Op (X × Y)) :
    overlap Y (A ⊗ₖ (1 : Op (X × Y))) =
      (Fintype.card Y : ℂ)⁻¹ • (left A ⊗ₖ (1 : Op X)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : b = d
  · simp [h,overlap,Matrix.one_apply,left]
  · simp [h,overlap]

variable [Nonempty Y] {R : TypedReturns β}

omit [Fintype X] in
theorem overlap_one : overlap Y (1 : Op ((X × Y) × (X × Y))) = 1 := by
  rw [← Matrix.one_kronecker_one,overlap_id,trace_one,Matrix.smul_kronecker,
    inv_smul_smul₀ (card_ne Y),Matrix.one_kronecker_one]

omit [DecidableEq Y] [Nonempty Y] in
theorem overlap_cone {A B : Op (X × Y)} (ha : A ∈ R.gates (τX.pair τY))
    (hb : B ∈ R.gates (τX.pair τY)) :
    tab (overlap Y (A ⊗ₖ B)) ∈ cone (tab '' R.gates (τX.pair τX)) := by
  have hx : firstThird X A ∈ R.gates ((τX.pair τX).pair τY) :=
    R.order (across_layout τX τX τY) _ (R.pair A ha _ R.one)
  have hy : lastTwo X B ∈ R.gates ((τX.pair τX).pair τY) :=
    R.order (.assoc τX τX τY) _ (R.pair _ R.one B hb)
  rw [overlap_pair,← trace_pair]
  exact cone_smul (subset_cone (tab '' R.gates (τX.pair τX)) ⟨_,R.trace _ (R.mul _ hx _ hy),rfl⟩)
    (Fintype.card Y : ℂ)⁻¹

theorem Interaction.contract {H : Op (X × Y)} (h : Interaction R τX τY H) :
    Interaction R τX τX (coupling H) := by
  have he : overlap Y (H ⊗ₖ H) ∈ R.lie (τX.pair τX) :=
    pair_contraction (S := R.gates (τX.pair τY)) (T := R.gates (τX.pair τY)) (R := R.gates (τX.pair τX))
      (overlap Y) (fun _ ha _ hb => overlap_cone ha hb) overlap_one
      h.infinitesimal h.infinitesimal
      (by rw [overlap_id,h.first,Matrix.zero_kronecker,smul_zero])
  rw [overlap_pair] at he
  have hs := (R.lie _).smul_mem (Fintype.card Y : ℂ) he
  rw [smul_inv_smul₀ (card_ne Y)] at hs
  exact ⟨hs,h.coupling_star,h.coupling_first,h.coupling_second⟩

end Holant.Channel.Mixing