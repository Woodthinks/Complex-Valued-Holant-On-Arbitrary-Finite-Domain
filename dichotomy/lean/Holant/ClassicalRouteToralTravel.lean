import Holant.ChannelFlagPhasedPassage
import Holant.ClassicalRouteLocalMarks
import Holant.ClassicalRoutePureBridge

/-! Alternating pure paths transport the toral weight classes in ordinary
slot coordinates. A closed path fixes every such class after an exponent
depending only on the alphabet. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem Wire.real_entries (h : W.Wire x y M) : Mᴴᵀ = M := by
  have e {a : N.Sources} {P : N.Profile a.val} {Q : N.Profile (N.σ a.val)}
      (h : Q = P.reverse (t := a)) (j : P.Point) :
      (Profile.wire a h j)ᴴᵀ = Profile.wire a h j ∧
        ((Profile.wire a h j)ᵀ)ᴴᵀ = (Profile.wire a h j)ᵀ := by
    subst Q
    change (1 : Op (P.Fiber j))ᴴᵀ = 1 ∧ ((1 : Op (P.Fiber j))ᵀ)ᴴᵀ = 1ᵀ
    simp only [Matrix.conjTranspose_one,Matrix.transpose_one,and_self]
  cases h with
  | forward a j => exact (e (W.dual a) j).1
  | backward a j => exact (e (W.dual a) j).2

abbrev routeFrame (A : W.Diagonal r) (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) :=
  (coordinates A x).valᴴ * M * (coordinates A y).val

omit [DecidableEq D] in
theorem routeFrame_mul (A : W.Diagonal r) (M : Matrix (SpaceAt x) (SpaceAt y) ℂ)
    (T : Matrix (SpaceAt y) (SpaceAt z) ℂ) :
    routeFrame A (M*T) = routeFrame A M * routeFrame A T := by
  simp only [routeFrame,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coordinates A y).val (coordinates A y).valᴴ,rot_right,Matrix.one_mul]

omit [DecidableEq D] in
theorem routeFrame_pair_wire (A : W.Diagonal r) (M : Matrix (SpaceAt x) (SpaceAt y) ℂ)
    {T : Matrix (SpaceAt y) (SpaceAt z) ℂ} (h : W.Wire y z T) :
    routeFrame A (M*T) = inFrame A M * (inFrame A T)ᴴᵀ := by
  simp only [routeFrame,inFrame,Matrix.conjTranspose_mul,Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.conjTranspose_conjTranspose,
    Matrix.transpose_transpose,h.real_entries,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coordinates A y).valᴴᵀ (coordinates A y).valᵀ,
    ← Matrix.transpose_mul,rot_right,Matrix.transpose_one,Matrix.one_mul]

variable (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
  (ha : W.Dual r A)

include ha H in
theorem Leap.weights_composed (g : W.Leap (r.updated w t) x y M) :
    Preserves (weightSpace A x) (weightSpace A y) (routeFrame A M) := by
  cases g with
  | pair v a c hr i j hb Q wire =>
    have hQ := (Passage.pair v a c hr i j hb Q).phased_weights A H w t ha
    have hw := wire.passage.phased_weights A H w t ha
    let B : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := Q.W
    change Preserves _ _ (routeFrame A (B * _))
    rw [routeFrame_pair_wire A B wire]
    exact hQ.mul (hw.mono fun _ _ e => star_ne_zero.mp e)

include ha H in
theorem Travel.weights_composed (g : W.Travel (r.updated w t) x y M) :
    Preserves (weightSpace A x) (weightSpace A y) (routeFrame A M) := by
  induction g with
  | refl =>
    rw [routeFrame,Matrix.mul_one,rot_left]
    exact Preserves.refl _
  | cons h _ ih =>
    rw [routeFrame_mul]
    exact (h.weights_composed H w t ha).mul ih

omit [DecidableEq D] in
theorem routeFrame_proportional (A : W.Diagonal r) (h : Proportional M) : Proportional (routeFrame A M) := by
  have hU : Proportional (coordinates A x).valᴴ := ⟨1,one_pos,by simp [rot_left],by simp [rot_right]⟩
  have hV : Proportional (coordinates A y).val := ⟨1,one_pos,by simp [rot_right],by simp [rot_left]⟩
  exact (hU.mul h).mul hV

include ha H in
theorem Travel.power_fixes_marks {M : Op (SpaceAt x)} (g : W.Travel (r.updated w t) x x M)
    (hf : W.Flat (r.updated w t)) :
    ∀ i j, ((routeFrame A M) ^ (Fintype.card D).factorial) i j ≠ 0 → tag A x i = tag A x j := by
  have hm := (g.weights_composed H w t ha).matches (tag_iff A x) (tag_iff A x)
  exact hm.power_fixes (routeFrame_proportional A (g.proportional hf)).column_live

end Holant.Pauli.Sites.Selection
