import Holant.ClassicalRouteReverseCoefficients
import Holant.ChannelFlagWalkWire

/-! With opposite physical slot frames, the coefficient of a pure pair
is exactly the framed coefficient of the actual leap that includes its
outgoing physical wire. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {x y z : W.Point} {F : W.Slots}
  {U : Matrix (SpaceAt y) (SpaceAt z) ℂ}

theorem Wire.framed (g : W.Wire y z U) (ho : W.Opposite F) :
    U * (chosen F z).valᴴ = (chosen F y).valᵀ * U := by
  ext x j
  have hc : ∃ i : SpaceAt y, HEq i j := by
    by_contra! hn
    have h := congrArg (fun T : Channel.Op (SpaceAt z) => T j j) g.mul_transpose.2
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at h
    have hz (i : SpaceAt y) : U i j = 0 := by rw [g.delta,ite_eq_right (hn i)]
    simp only [hz,mul_zero,Finset.sum_const_zero] at h
    exact zero_ne_one h
  obtain ⟨i,hi⟩ := hc
  rw [g.columns ho i j hi,Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [g.delta,ite_eq_left hi,Matrix.transpose_apply,mul_one]
  · intro l _ hl
    rw [g.delta,ite_eq_right (fun eq => hl (eq_of_heq (eq.trans hi.symm))),mul_zero]
  simp

theorem Wire.pair_frame (g : W.Wire y z U) (ho : W.Opposite F)
    (T : Matrix (SpaceAt x) (SpaceAt y) ℂ) :
    (chosen F x).val * (T * U) * (chosen F z).valᴴ = ((chosen F x).val * T * (chosen F y).valᵀ) * U := by
  simp only [Matrix.mul_assoc,g.framed ho]

theorem Wire.frame_unique (g : W.Wire y z U) (ho : W.Opposite F) {F' : W.Slots} (ho' : W.Opposite F')
    (h : chosen F y = chosen F' y) : chosen F z = chosen F' z := by
  have eq : U * (chosen F z).valᴴ = U * (chosen F' z).valᴴ := by rw [g.framed ho,g.framed ho',h]
  have eq' := congrArg (fun T => Uᵀ*T) eq
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g.mul_transpose.2,Matrix.one_mul,Matrix.one_mul] at eq'
  apply Subtype.ext
  simpa only [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose eq'

theorem Wire.pair_entries (g : W.Wire y z U) (ho : W.Opposite F)
    (T : Matrix (SpaceAt x) (SpaceAt y) ℂ) (S : Set ℂ) {c : ℂ}
    (h : ∀ i j, (c • ((chosen F x).val * (T * U) * (chosen F z).valᴴ)) i j ∈ S) :
    ∀ i j, (c • ((chosen F x).val * T * (chosen F y).valᵀ)) i j ∈ S := by
  intro i j
  have hc : ∃ k : SpaceAt z, HEq j k := by
    by_contra! hn
    have h := congrArg (fun T : Channel.Op (SpaceAt y) => T j j) g.mul_transpose.1
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at h
    have hz (k : SpaceAt z) : U j k = 0 := by rw [g.delta,ite_eq_right (hn k)]
    simp only [hz,mul_zero,Finset.sum_const_zero] at h
    exact zero_ne_one h
  obtain ⟨k,hk⟩ := hc
  have h' := h i k
  rw [g.pair_frame ho,Matrix.smul_apply,Matrix.mul_apply,Finset.sum_eq_single j] at h'
  · rw [g.delta,ite_eq_left hk,mul_one] at h'
    exact h'
  · intro l _ hl
    rw [g.delta,ite_eq_right (fun eq => hl (eq_of_heq (eq.trans hk.symm))),mul_zero]
  simp

end Holant.Pauli.Sites.Selection
