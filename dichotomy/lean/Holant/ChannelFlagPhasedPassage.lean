import Holant.ClassicalTurnClosed
import Holant.ChannelFlagSurveySpots

/-! The flat stationarity conditions give matched projective transports
after every toral phase change. The weight conservation law transfers
along the branch support identity, so the marks need no recalculation. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Gauge Holant.Cook.Directed Conditional Slot Change Assembly
open Holant.Channel.Filtration.Local Holant.Pauli.Torus
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Holant.Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  (A : W.Diagonal r) (H : Pauli.Physical S)
  {u : V} (a : W.LabelsAt u)
  (w t : ∀ u, Directions (r.localDirections u))

include H in
theorem phased_support (c : ℂ) (hc : c ≠ 0) (x : Config (W.Row u a)) :
    Change.Torus.turn (basisAt A a) (c • W.ketAt (r.updated w t) u a) x ≠ 0 →
    Change.Torus.turn (basisAt A a) (c • W.ketAt (filteredAt r w) u a) x ≠ 0 := by
  obtain ⟨d,_,hd⟩ := adjusted_formula A a (w u) (t u) H
  obtain ⟨b,hb,he⟩ := adjusted_formula A a (w u) 0 H
  rw [phase_zero (w u)] at he
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
  change c * Change.Torus.turn (basisAt A a)
      (Slot.Array.localKet (W.grids u) (r.rotatedInput (w u) (t u)) a) x ≠ 0 →
    c * Change.Torus.turn (basisAt A a)
      (Slot.Array.localKet (W.grids u) (r.expanded (w u)) a) x ≠ 0
  rw [hd x, he x]
  intro hx
  exact mul_ne_zero hc (mul_ne_zero
    (mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun _ _ => Slot.Toral.weight_ne _ _))
    (right_ne_zero_of_mul (right_ne_zero_of_mul hx)))

include H in
theorem transmit_phased {c : ℂ} (hf : c • W.ketAt (r.updated w t) u a ≠ 0)
    {i j : W.Positions u} (Q : Change.Paired (c • W.ketAt (r.updated w t) u a) i j)
    (s : W.Positions u) (p : W.Row u a s → ℝ) (hp : p ∈ imageAt A a s) :
    ∃ q : ∀ l, W.Row u a l → ℝ, (∀ l, q l ∈ imageAt A a l) ∧ q s = p ∧
      ∀ x y, (Q.rotated (basisAt A a)).val x y ≠ 0 → q i x + q j y = 0 := by
  by_cases h : ∃ l, l ≠ s.1
  · obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨y,b,hy,hs,he⟩ := constant_sum A a (w u) H c s.1 h z hz
    have hc : c ≠ 0 := fun e => hf (by rw [e,zero_smul])
    let q := fun l => directionAt A a l (y l.1)
    refine ⟨q,fun l => ⟨_,hy l.1,rfl⟩,congrArg (directionAt A a s) hs,?_⟩
    exact Q.centered_on_pair (basisAt A a) q
      (fun l => Slot.Toral.axis_sum ((A ⟨u,l.1⟩).label (a l.1)) l.2 (y l.1))
      b hf (fun x hx => he x (phased_support A H a w t c hc x hx))
  exact ⟨0,fun l => Submodule.zero_mem _,(small_axis A a s h hp).symm,by simp⟩

include H in
theorem pair_weight_phased {c : ℂ} (hf : Change.Ready (c • W.ketAt (r.updated w t) u a))
    {i j : W.Positions u} (Q : Change.Paired (c • W.ketAt (r.updated w t) u a) i j) :
    Slot.Toral.Preserves (imageAt A a i) (imageAt A a j)
      (Q.rotated (basisAt A a)).val := by
  constructor
  · intro p hp
    obtain ⟨q,hq,hi,he⟩ := transmit_phased A H a w t (ready_live hf) Q i p hp
    exact ⟨-q j,Submodule.neg_mem _ (hq j),fun x y hxy => by
      rw [← hi]
      exact eq_neg_of_add_eq_zero_left (he x y hxy)⟩
  · intro p hp
    obtain ⟨q,hq,hj,he⟩ := transmit_phased A H a w t (ready_live hf) Q j p hp
    exact ⟨-q i,Submodule.neg_mem _ (hq i),fun y x hxy => by
      rw [← hj]
      exact eq_neg_of_add_eq_zero_right (he x y hxy)⟩

include H in
theorem Passage.phased_weights (ha : W.Dual r A)
    {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : W.Passage (r.updated w t) x y M) :
    Slot.Toral.Preserves (weightSpace A x) (weightSpace A y) (inFrame A M) := by
  cases h with
  | forward s z => exact (Passage.forward (W := W) (f := filteredAt r w) s z).weights A w H ha
  | backward s z => exact (Passage.backward (W := W) (f := filteredAt r w) s z).weights A w H ha
  | pair u a c h i j b Q => exact pair_weight_phased A H a w t h Q

omit [DecidableEq D] in
theorem matches_of_weights {F : W.Slots} (hf : W.Reads A F)
    {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : Slot.Toral.Preserves (weightSpace A x) (weightSpace A y) (inFrame A M)) :
    Slot.Toral.Matches (tag A x) (tag A y) ((chosen F x).val * M * (chosen F y).valᵀ) := by
  have e := ((preserves_difference A hf x).adjoint.mul h).mul
    (preserves_difference A hf y).adjoint.transpose
  rw [inFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.transpose_mul] at e
  simp only [← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc _ (coordinates A x).val, rot_right, Matrix.mul_one,
    Matrix.mul_assoc _ (coordinates A y).valᴴᵀ, ← Matrix.transpose_mul, rot_right,
    Matrix.transpose_one, Matrix.mul_one] at e
  exact e.matches (tag_iff A x) (tag_iff A y)

include H in
theorem Flat.phased_normalized {F : W.Slots} (ha : W.Dual r A) (hF : W.Reads A F)
    (hf : W.Flat (r.updated w t)) : W.Normalized (r.updated w t) A F := by
  intro x y M e
  exact ⟨matches_of_weights A hF (e.phased_weights A H w t ha),
    (hf.passage e).frame (chosen F x) (chosen F y)⟩

end Holant.Pauli.Sites.Selection
