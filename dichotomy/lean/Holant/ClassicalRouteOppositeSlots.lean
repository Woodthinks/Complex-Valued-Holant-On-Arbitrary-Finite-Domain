import Holant.ClassicalRouteFramedPair
import Holant.ChannelFlagCalibratedSlots

/-! Given a choice of one end of each physical slot, retain the frame
at that end and reflect it to its opposite incidence. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Holant.Channel Holant.Cook.Directed Gauge
open scoped Classical

namespace FiniteForm

variable {X : Type} [Fintype X] [DecidableEq X]

theorem opposite_involution (U : Rot X) : opposite (opposite U) = U := by
  apply Subtype.ext
  change (U.valᴴᵀ)ᴴᵀ = U.val
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.transpose_transpose,
    Matrix.conjTranspose_conjTranspose]

end FiniteForm

namespace Sites.Profile

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {t : N.Sources} {P : N.Profile t.val} {Q : N.Profile (N.σ t.val)}

def mirrorFrames (e : Q = P.reverse (t := t)) (U : P.Frames) : Q.Frames :=
  cast (congrArg (fun T => T.Frames) e.symm) (fun j i => FiniteForm.opposite (U j i))

def pullFrames (e : Q = P.reverse (t := t)) (U : Q.Frames) : P.Frames :=
  fun j i => FiniteForm.opposite (cast (congrArg (fun T => T.Frames) e) U j i)

theorem flip_surj (e : Q = P.reverse (t := t)) : Function.Surjective (flip t e) := by
  subst Q
  exact fun b => ⟨b,rfl⟩

theorem mirrorFrames_at (e : Q = P.reverse (t := t)) (F : P.Frames) (G : Q.Frames) (a : P.Point)
    (h : F a.1 a.2 = pullFrames e G a.1 a.2) :
    mirrorFrames e F (flip t e a).1 (flip t e a).2 = G (flip t e a).1 (flip t e a).2 := by
  subst Q
  change FiniteForm.opposite (F a.1 a.2) = G a.1 a.2
  let T : Rot (P.Fiber a) := G a.1 a.2
  change F a.1 a.2 = @FiniteForm.opposite (P.Fiber a) (P.L.dim a.1 a.2) (P.L.eq a.1 a.2) T at h
  rw [h,FiniteForm.opposite_involution]

end Sites.Profile

namespace Sites.Selection

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

theorem choose_opposite_slots (B : W.Slots) (keep : W.Point → Prop) (hk : ∀ x, keep (W.peer x) ↔ ¬keep x) :
    ∃ F : W.Slots, W.Opposite F ∧ ∀ x, keep x → chosen F x = chosen B x := by
  let U (t : N.Sources) : (W.item t.val).Frames := fun j i =>
    if keep ⟨t.val,j,i⟩ then B t.val j i else Profile.pullFrames (W.dual t) (B (N.σ t.val)) j i
  let L : ∀ q : N.Sources ⊕ N.Sources, (W.item (N.sides q)).Frames
    | .inl t => U t
    | .inr t => Profile.mirrorFrames (W.dual t) (U t)
  let F := Equiv.piCongrLeft (fun p => (W.item p).Frames) N.sides L
  have hq (q : N.Sources ⊕ N.Sources) : F (N.sides q) = L q :=
    congrFun ((Equiv.piCongrLeft (fun p => (W.item p).Frames) N.sides).symm_apply_apply L) q
  refine ⟨F,fun t => ?_,?_⟩
  · have h1 : F t.val = U t := hq (.inl t)
    have h2 : F (N.σ t.val) = L (.inr t) := hq (.inr t)
    rw [h1,h2]
    exact cast_heq _ _
  intro x hx
  obtain ⟨p,a⟩ := x
  obtain ⟨p',rfl⟩ := N.sides.surjective p
  cases p' with
  | inl t =>
    change F t.val a.1 a.2 = B t.val a.1 a.2
    rw [show F t.val = U t from hq (.inl t)]
    exact ite_eq_left hx
  | inr t =>
    obtain ⟨a',rfl⟩ := Profile.flip_surj (W.dual t) a
    let x' : W.Point := ⟨t.val,a'⟩
    have he : W.peer x' = ⟨N.σ t.val,Profile.flip t (W.dual t) a'⟩ :=
      Wire.end_eq (Wire.forward (W := W) t a')
    have hn : ¬keep x' := (hk x').mp (he.symm ▸ hx)
    change F (N.σ t.val) (Profile.flip t (W.dual t) a').1 (Profile.flip t (W.dual t) a').2 = _
    rw [show F (N.σ t.val) = Profile.mirrorFrames (W.dual t) (U t) from hq (.inr t)]
    exact Profile.mirrorFrames_at (W.dual t) (U t) (B (N.σ t.val)) a' (ite_eq_right hn)

end Sites.Selection

end Holant.Pauli
