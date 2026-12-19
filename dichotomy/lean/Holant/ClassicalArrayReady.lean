import Holant.ClassicalArrayTerminal
import Holant.ClassicalRelabel

/-!
# Every surviving branch is ready

This result supplies full individual supports and a terminal cut for
every right subset of formal positions at once. The chosen scalar is
irrelevant on a zero branch.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Array

open Change Conditional Replay Assembly

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)] {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) {f : Config B → ℂ}
  {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}
  {A : Audience α D} {R : ∀ t, Placement α D (B t)}

def Supports (A : Audience α D) (R : ∀ t, Placement α D (B t))
    (E : ∀ t, J t → Op (B t)) (f : Config B → ℂ) : Prop :=
  ∀ t a, A.single (R t) (powerAt (reduced_psd (project E f a) (Change.Bundle.one B t)) 0)

def Cuts (A : Audience α D) (R : ∀ t, Placement α D (B t)) (f : Config B → ℂ) : Prop :=
  ∀ t i s, (⟨t,i⟩ : Positions L) ∉ s →
    Recoverable A (R t) (Center.retain (family E) (table L f t i s))

variable [∀ t, DecidableEq (J t)]
  (Hphys : Physical S) (hf : Available P S f)
  (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
  (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
  (hn : ∀ t, K t ≠ 0)
  (k : ∀ t, (L t).Minimal (Grid.allowed (P t) S A (R t)))
  (hr : Supports A R E f) (hw : Cuts L A R f)

include Hphys hf h hs hn k hr hw

theorem ready :
    ∃ c : Config J → ℂ, (∀ a, c a ≠ 0) ∧
      ∀ a, localKet L f a ≠ 0 → Change.Ready (c a • localKet L f a) := by
  have ex (a : Config J) :
      ∃ c : ℂ, c ≠ 0 ∧ (localKet L f a ≠ 0 → NormOne (c • localKet L f a)) := by
    by_cases ha : localKet L f a = 0
    · exact ⟨1,one_ne_zero,fun g => (g ha).elim⟩
    obtain ⟨c,hc,hu⟩ := normalize ha
    exact ⟨c,hc,fun _ => hu⟩
  choose c hc hu using ex
  refine ⟨c,hc,fun a ha => ⟨hu a ha,?_,?_⟩⟩
  · rintro ⟨t,i⟩
    have hp := Filtration.Positive.licensed_slot L a t i Hphys hf h hs (hr t) ha
    rw [reduced_scale]
    exact hp.smul (scaled (hc a))
  rintro ⟨t,i⟩ s ht Y hY W
  exact (terminal L t i s ht hc hu Hphys hf h hs hn k (hr t) (hw t i s ht) a ha).bundle W

end Slot.Array

end Holant.Pauli

