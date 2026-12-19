import Holant.ClassicalReplay
import Holant.ClassicalMirror

/-!
# Local replay in a cover

Each incidence may have many contexts. An accepted projection or
swap must replay in every context of its own incidence. To prove
acceptance at one chosen incidence we only extend its context across
the current vertex. The incident edges at other vertices are left
unassigned.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay

open Conditional Center MatchedSpace

variable {C D X Y I : Type}

structure Audience (C D : Type) where
  ctx : ∀ {X : Type}, Placement C D X → Set (System C D)

namespace Audience

variable (A : Audience C D)

def single (P : Placement C D X) (M : Op X) : Prop :=
  ∀ W ∈ A.ctx P, W.Has P M

def double (P : Placement C D X) (M : Op (X × X)) : Prop :=
  ∀ W ∈ A.ctx P, W.Has (P.pair P) M

def agrees (P : Placement C D X) (W T : System C D) : Prop :=
  (∀ M, W.Has P M → T.Has P M) ∧
  (∀ M, W.Has (P.pair P) M → T.Has (P.pair P) M)

variable {B : I → Type} {P : ∀ i, Placement C D (B i)}

def localAt (P : ∀ i, Placement C D (B i)) (usable : System C D → Prop) : Prop :=
  ∀ i, ∀ W ∈ A.ctx (P i), ∃ T, usable T ∧ agrees (P i) T W ∧
    ∀ j, ∃ U ∈ A.ctx (P j), agrees (P j) U T

structure Input (P : ∀ i, Placement C D (B i)) (T : System C D) : Prop where
  one : ∀ j M, A.single (P j) M → T.Has (P j) M
  two : ∀ j M, A.double (P j) M → T.Has ((P j).pair (P j)) M

variable {A} {usable : System C D → Prop}

theorem localAt.replay (h : A.localAt P usable) (i : I) {W : System C D}
    (hw : W ∈ A.ctx (P i)) :
    ∃ T, usable T ∧ agrees (P i) T W ∧ A.Input P T := by
  obtain ⟨T,ht,ha,g⟩ := h i W hw
  refine ⟨T,ht,ha,?_,?_⟩
  · intro j M u
    obtain ⟨U,hu,hg⟩ := g j
    exact hg.1 _ (u U hu)
  intro j M u
  obtain ⟨U,hu,hg⟩ := g j
  exact hg.2 _ (u U hu)

theorem localAt.one (h : A.localAt P usable) (i : I) {M : Op (B i)}
    (k : ∀ T, usable T → A.Input P T → T.Has (P i) M) :
    A.single (P i) M := by
  intro W hw
  obtain ⟨T,ht,ha,hg⟩ := h.replay i hw
  exact ha.1 _ (k T ht hg)

theorem localAt.two (h : A.localAt P usable) (i : I) {M : Op (B i × B i)}
    (k : ∀ T, usable T → A.Input P T → T.Has ((P i).pair (P i)) M) :
    A.double (P i) M := by
  intro W hw
  obtain ⟨T,ht,ha,hg⟩ := h.replay i hw
  exact ha.2 _ (k T ht hg)

variable (A : Audience C D)

def parallel (P : Placement C D X) (Q : Placement C D Y) : Prop :=
  ∀ W ∈ A.ctx Q, ∃ T ∈ A.ctx P, agrees Q T W

variable {A} {P' : Placement C D X} {Q : Placement C D Y} {e : X ≃ Y}

theorem parallel.mirror (h : A.parallel P' Q) (he : Placement.Order P'.dual Q e)
    {M : Op X} (hm : A.single P' M) : A.single Q (Conditional.mirror e M) := by
  intro W hw
  obtain ⟨T,ht,ha⟩ := h W hw
  exact ha.1 _ (T.move he.inverse (T.transpose (hm T ht)))

theorem parallel.reverse (h : A.parallel P' Q) (he : Placement.Order P'.dual Q e)
    {M : Op (X × X)} (hm : A.double P' M) :
    A.double Q (Conditional.mirror (e.prodCongr e) M) := by
  intro W hw
  obtain ⟨T,ht,ha⟩ := h W hw
  have g := T.transpose (hm T ht)
  rw [Physical.dual_pair] at g
  exact ha.2 _ (T.move (he.parallel he).inverse g)

end Audience

end Replay

end Holant.Pauli

