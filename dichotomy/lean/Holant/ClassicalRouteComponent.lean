import Holant.ClassicalRouteCycleClass
import Holant.ClassicalRouteInverse

/-! A recurrent unregistered path stays in its oriented component.
Choose one orientation across every physical wire and one base point
in every component. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Unregistered

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

omit [DecidableEq D] in
def componentSetoid (hr : W.Recurrent f) : Setoid (W.Unregistered f) where
  r x y := ∃ M, W.Travel f x.val y.val M
  iseqv := by
    refine ⟨fun x => ⟨1,.refl x.val⟩,?_,?_⟩
    · rintro x y ⟨_,h⟩
      exact h.return_path hr x.property
    rintro x y z ⟨_,h⟩ ⟨_,g⟩
    exact ⟨_,h.append g⟩

omit [DecidableEq D] in
abbrev Component (hr : W.Recurrent f) := Quotient (componentSetoid hr)

omit [DecidableEq D] in
abbrev component (hr : W.Recurrent f) (x : W.Unregistered f) : Component hr := Quotient.mk'' x

omit [DecidableEq D] in
theorem based_path (hr : W.Recurrent f) (x : W.Unregistered f) :
    ∃ T, W.Travel f (component hr x).out.val x.val T := Quotient.exact (Quotient.out_eq (component hr x))

variable (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p)) (hr : W.Recurrent f)

include he H hf hs hr in
theorem choose_direction (hfull : W.FullAt f) :
    ∃ keep : W.Unregistered f → Prop,
      (∀ x, keep (peerState x) ↔ ¬keep x) ∧
      ∀ (x y : W.Unregistered f) (T : Matrix (SpaceAt x.val) (SpaceAt y.val) ℂ),
        W.Travel f x.val y.val T → (keep x ↔ keep y) := by
  obtain ⟨q,hq,hp,_,keep,_,hk⟩ := choose_oriented_cuts (he := he) hf hs H hr hfull
  let tag : W.Unregistered f → Cycles hf hs (shiftPerm (he := he) hf hs H hr) :=
    fun x => Quotient.mk'' (stream hf hs x)
  refine ⟨fun x => keep (tag x),fun x => ?_,fun x y T h => ?_⟩
  · have e : tag (peerState x) = reverseCycle (he := he) hf hs H hr hq hp (tag x) :=
      congrArg Quotient.mk'' (reverseAt_peer (he := he) H hf hs x hq hp).symm
    change keep (tag x.peerState) ↔ ¬ keep (tag x)
    rw [e]
    exact hk (tag x)
  obtain ⟨n,g⟩ := h.counted
  have e : tag x = tag y := Quotient.sound (same_cycle_prefix (he := he) H hf hs hr (x := x) (y := y) g)
  change keep (tag x) ↔ keep (tag y)
  rw [e]

end Holant.Pauli.Sites.Selection.Unregistered
