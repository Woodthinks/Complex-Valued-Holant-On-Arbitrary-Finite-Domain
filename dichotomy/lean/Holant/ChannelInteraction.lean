import Holant.ChannelReturns

/-!
# Removing the one-wire terms

The scalar term is subtracted once. After subtracting the normalized
first marginal the residual has trace zero. Subtracting its second
marginal therefore leaves both partial traces zero.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem left_sub (A B : Op (X × Y)) : left (A-B) = left A - left B := by
  ext i j
  simp [left,Finset.sum_sub_distrib]

omit [Fintype Y] in
theorem right_sub (A B : Op (X × Y)) : right (A-B) = right A - right B := by
  ext i j
  simp [right,Finset.sum_sub_distrib]

omit [Fintype X] in
theorem left_star (A : Op (X × Y)) : (left A)ᴴ = left Aᴴ := by
  ext i j
  simp [left,star_sum]

omit [Fintype Y] in
theorem right_star (A : Op (X × Y)) : (right A)ᴴ = right Aᴴ := by
  ext i j
  simp [right,star_sum]

variable [DecidableEq X] [DecidableEq Y]

structure Interaction (R : TypedReturns β) (a : Tag β X) (b : Tag β Y) (H : Op (X × Y)) : Prop where
  infinitesimal : H ∈ R.lie (a.pair b)
  hermitian : Hᴴ = H
  first : left H = 0
  second : right H = 0

theorem remove_local [Nonempty X] [Nonempty Y] (R : TypedReturns β) {H : Op (X × Y)}
    (hh : H ∈ R.lie (τX.pair τY)) (hs : H.IsHermitian) (hn : ¬Local H) :
    ∃ M : Op (X × Y), Interaction R τX τY M ∧ M ≠ 0 := by
  let A := (Fintype.card Y : ℂ)⁻¹ • left H
  have ha : A ∈ R.lie τX := (R.lie τX).smul_mem _ (R.close hh)
  have hA : Aᴴ = A := by simp [A,left_star,hs.eq]
  let N := H - A ⊗ₖ (1 : Op Y)
  have hk : N ∈ R.lie (τX.pair τY) := (R.lie _).sub_mem hh (R.onLeft τY ha)
  have hN : Nᴴ = N := by
    rw [show N = H - A ⊗ₖ (1 : Op Y) from rfl,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hA,hs.eq]
  have hz : left N = 0 := by
    rw [show N = H - A ⊗ₖ (1 : Op Y) from rfl,left_sub,left_tensor,Matrix.trace_one]
    exact sub_eq_zero.mpr (smul_inv_smul₀ (card_ne Y) (left H)).symm
  let B := (Fintype.card X : ℂ)⁻¹ • right N
  have hb : B ∈ R.lie τY := (R.lie τY).smul_mem _ (R.closeFirst hk)
  have hB : Bᴴ = B := by simp [B,right_star,hN]
  have ht : trace B = 0 := by
    rw [show B = (Fintype.card X : ℂ)⁻¹ • right N from rfl,Matrix.trace_smul,
      right_trace,← left_trace N,hz,Matrix.trace_zero,smul_zero]
  refine ⟨N - (1 : Op X) ⊗ₖ B,
    ⟨(R.lie _).sub_mem hk (R.onRight τX hb),?_,?_,?_⟩,?_⟩
  · rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hN,hB]
  · rw [left_sub,hz,left_tensor,ht,zero_smul,sub_zero]
  · rw [right_sub,right_tensor,Matrix.trace_one]
    exact sub_eq_zero.mpr (smul_inv_smul₀ (card_ne X) (right N)).symm
  · intro he
    exact hn ⟨A,B,hA,hB,(sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he))⟩

theorem gram_interaction (R : TypedReturns β) {M : Op (X × X)} (hg : GramObstruction M)
    (hm : M ∈ R.gates (τX.pair τX)) :
    ∃ H : Op (X × X), Interaction R τX τX H ∧ H ≠ 0 := by
  have : Nonempty X := by
    by_contra! he
    exact hg.2.2 ⟨0,0,Subsingleton.elim _ _⟩
  obtain ⟨H,ha,hb,hc⟩ := gram_direction R.one R.mul hg hm
  exact remove_local R ha hb hc

end Holant.Channel.Mixing