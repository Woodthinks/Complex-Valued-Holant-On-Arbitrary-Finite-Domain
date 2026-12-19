import Holant.ClassicalRouteLeapPhase
import Holant.ClassicalRouteStream

/-! Moving an outgoing phase through a wire preserves its toral form.
Every corrected counted path can also be read as an original counted
path with the same endpoints and number of visits. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem Wire.outgoing_phase (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) (g : W.Wire x y M) {p : SpaceAt x → ℝ} (hp : p ∈ weightSpace A x) :
    ∃ q ∈ weightSpace A y, Mᵀ * (angleGate (coordinates A x) p)ᵀ * M = angleGate (coordinates A y) q := by
  let U := (coordinates A x).val
  let V := (coordinates A y).val
  let T := (inFrame A M)ᴴᵀ
  have h := (g.passage : W.Passage (r.updated w t) x y M).phased_weights A H w t ha
  have h' : Preserves (weightSpace A x) (weightSpace A y) T := h.mono (fun _ _ e => star_ne_zero.mp e)
  obtain ⟨q,hq,he⟩ := h'.there p hp
  let B := Matrix.diagonal (angleUnit ∘ p)
  let E := Matrix.diagonal (angleUnit ∘ q)
  have ht : T = Uᵀ * M * V := by
    change (Uᴴ * M * Vᴴᵀ)ᴴᵀ = _
    simp only [Matrix.conjTranspose_mul,Matrix.transpose_mul,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.transpose_transpose,g.real_entries,Matrix.mul_assoc]
  have hDiag : B*T = T*E := by
    ext i j
    change (Matrix.diagonal (angleUnit ∘ p) * T) i j = (T * Matrix.diagonal (angleUnit ∘ q)) i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : T i j = 0
    · rw [h,mul_zero,zero_mul]
    change angleUnit (p i) * T i j = T i j * angleUnit (q j)
    rw [he i j h,mul_comm]
  have hU : Uᴴᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul,rot_right,Matrix.transpose_one]
  have hV : V * Vᴴ = 1 := rot_right _
  have hBt : (angleGate (coordinates A x) p)ᵀ = Uᴴᵀ * B * Uᵀ := by
    change (U * B * Uᴴ)ᵀ = _
    rw [Matrix.transpose_mul,Matrix.transpose_mul,show Bᵀ = B from Matrix.diagonal_transpose _,Matrix.mul_assoc]
  have e : (angleGate (coordinates A x) p)ᵀ * M = M * angleGate (coordinates A y) q := by
    have h := congrArg (fun L => Uᴴᵀ * L * Vᴴ) hDiag
    rw [ht] at h
    rw [hBt]
    change (Uᴴᵀ * B * Uᵀ) * M = M * (V*E*Vᴴ)
    simp only [Matrix.mul_assoc] at h ⊢
    rw [hV,Matrix.mul_one,← Matrix.mul_assoc Uᴴᵀ Uᵀ,hU,Matrix.one_mul] at h
    exact h
  refine ⟨q,hq,?_⟩
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,g.transpose_inverse.2,Matrix.one_mul]

theorem Leap.unphase (A : W.Diagonal r) (H : Pauli.Physical S)
    (w t : ∀ u, Directions (r.localDirections u)) (hf : W.Flat (filteredAt r w))
    (g : W.Leap (r.updated w t) x y M) : ∃ T, W.Leap (filteredAt r w) x y T := by
  cases g with
  | pair v a c h i j hb Q e =>
    obtain ⟨T,hT,_⟩ := pairedWire_unphase A H w t hf a h hb Q e
    exact ⟨T,hT⟩

theorem CountedTravel.unphase (A : W.Diagonal r) (H : Pauli.Physical S)
    (w t : ∀ u, Directions (r.localDirections u)) (hf : W.Flat (filteredAt r w))
    {n : ℕ} (g : CountedTravel W (r.updated w t) x y M n) :
    ∃ T, CountedTravel W (filteredAt r w) x y T n := by
  induction g with
  | start => exact ⟨1,.start _⟩
  | next _ h ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨T,hT⟩ := h.unphase A H w t hf
    exact ⟨M*T,hM.next hT⟩

end Holant.Pauli.Sites.Selection
