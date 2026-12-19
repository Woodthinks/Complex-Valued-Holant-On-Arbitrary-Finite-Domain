import Holant.ClassicalRouteFramedPair
import Holant.ClassicalRouteToralTravel

/-! A finite entry menu on one oriented framed pure transfer also covers
the opposite orientation, by transposition and wire reindexing. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection} {F : W.Slots}
  {x y x' y' : W.Point}
  {U : Matrix (SpaceAt x) (SpaceAt x') ℂ} {V' : Matrix (SpaceAt y) (SpaceAt y') ℂ}

theorem Wire.peer_index (g : W.Wire x x' U) (i : SpaceAt x) : ∃ j : SpaceAt x', HEq i j := by
  by_contra! hn
  have h := congrArg (fun T : Channel.Op (SpaceAt x) => T i i) g.mul_transpose.1
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at h
  have hz (j : SpaceAt x') : U i j = 0 := by rw [g.delta,ite_eq_right (hn j)]
  simp only [hz,mul_zero,Finset.sum_const_zero] at h
  exact zero_ne_one h

theorem Wire.mul_at_peer {Z : Type} (g : W.Wire x x' U) (K : Matrix Z (SpaceAt x) ℂ)
    (z : Z) (i : SpaceAt x) (j : SpaceAt x') (h : HEq i j) : (K*U) z j = K z i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [g.delta,ite_eq_left h,mul_one]
  · intro k _ hk
    rw [g.delta,ite_eq_right (fun he => hk (eq_of_heq (he.trans h.symm))),mul_zero]
  simp

theorem Wire.transpose_mul_at_peer {Z : Type} (g : W.Wire x x' U) (K : Matrix (SpaceAt x) Z ℂ)
    (i : SpaceAt x) (j : SpaceAt x') (z : Z) (h : HEq i j) : (Uᵀ*K) j z = K i z := by
  have e := g.mul_at_peer Kᵀ z i j h
  rw [← Matrix.transpose_apply (Kᵀ*U) j z,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_apply] at e
  exact e

theorem Wire.framed_sides (g : W.Wire x x' U) (ho : W.Opposite F) :
    (chosen F x').val * Uᵀ = Uᵀ * ((chosen F x).valᴴ)ᵀ := by
  have h := congrArg (fun T => Tᵀ) g.real_entries
  rw [Matrix.transpose_transpose] at h
  have eq := congrArg Matrix.conjTranspose (g.framed ho)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,h] using eq

theorem reverse_framed (g : W.Wire x x' U) (h : W.Wire y y' V') (ho : W.Opposite F)
    (T : Matrix (SpaceAt x) (SpaceAt y) ℂ) :
    (chosen F y').val * (V'ᵀ*Tᵀ*U) * (chosen F x').valᴴ =
      V'ᵀ * ((chosen F x).val * T * (chosen F y).valᴴ)ᵀ * U := by
  simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [g.framed ho,← Matrix.mul_assoc (chosen F y').val V'ᵀ,h.framed_sides ho]
  simp only [Matrix.mul_assoc]

theorem reverse_framed_entries (g : W.Wire x x' U) (h : W.Wire y y' V') (ho : W.Opposite F)
    (T : Matrix (SpaceAt x) (SpaceAt y) ℂ) (M : Set ℂ) {c : ℂ}
    (hM : ∀ i j, (c • ((chosen F y').val * (V'ᵀ*Tᵀ*U) * (chosen F x').valᴴ)) i j ∈ M) :
    ∀ i j, (c • ((chosen F x).val * T * (chosen F y).valᴴ)) i j ∈ M := by
  intro i j
  obtain ⟨i',hi⟩ := g.peer_index i
  obtain ⟨j',hj⟩ := h.peer_index j
  have eq := hM j' i'
  rw [reverse_framed g h ho,Matrix.smul_apply,g.mul_at_peer _ j' i i' hi,
    h.transpose_mul_at_peer _ j j' i hj,Matrix.transpose_apply] at eq
  exact eq

end Holant.Pauli.Sites.Selection
