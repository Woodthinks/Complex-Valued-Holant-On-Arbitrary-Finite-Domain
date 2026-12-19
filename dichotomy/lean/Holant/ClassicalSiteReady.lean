import Holant.ClassicalSiteSelection

/-!
# Simultaneous decomposition of all site kets

After bounded coherent refinement, every nonzero branch has the
rank-change property at every formal position. The conclusion is
unconditional on the arithmetic replay when used over the complex
numbers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites.Selection

open Conditional Replay Slot Change

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} (W : N.Selection)

abbrev J (p : Σ v, I v) := (W.item p).J
abbrev E (v : V) (i : I v) := (W.item ⟨v,i⟩).E
abbrev grids (v : V) (i : I v) : Grid (W.E v i) := (W.item ⟨v,i⟩).L
abbrev LabelsAt (v : V) := Config (Local I W.J v)
abbrev Positions (v : V) := Slot.Array.Positions (W.grids v)
abbrev Row (v : V) (a : W.LabelsAt v) := Slot.Array.Row (W.grids v) a
abbrev ket (v : V) (a : W.LabelsAt v) := Slot.Array.localKet (W.grids v) (N.ket v) a

def Complete : Prop :=
  ∀ v, ∃ c : W.LabelsAt v → ℂ, (∀ a, c a ≠ 0) ∧
    ∀ a, W.ket v a ≠ 0 → Change.Ready (c a • W.ket v a)

variable [∀ p, DecidableEq (B p)]

structure Replayed (A : Audience α D) (R : ∀ p, Placement α D (B p)) : Prop where
  qualified : W.Qualified A R
  supports : ∀ v, Slot.Array.Supports A (fun i => R ⟨v,i⟩) (W.E v) (N.ket v)
  cuts : ∀ v, Slot.Array.Cuts (W.grids v) A (fun i => R ⟨v,i⟩) (N.ket v)

variable [DecidableEq D] [Nonempty D]
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}

theorem complete (H : Physical S) (h : W.Replayed A R) : W.Complete := by
  intro v
  exact Slot.Array.ready (W.grids v) (A := A) (R := fun i => R ⟨v,i⟩)
    (K := fun i => N.active ⟨v,i⟩) H (N.available v) (fun i => (h.qualified ⟨v,i⟩).1)
    (fun i => N.supports_rho ⟨v,i⟩) (fun i => N.active_ne ⟨v,i⟩)
    (fun i => (h.qualified ⟨v,i⟩).2) (h.supports v) (h.cuts v)

theorem ordinary (N : Sites S I B) (H : Physical S) :
    ∃ U : N.Selection, U.Complete ∧ U.Replayed (Audience.empty C D) N.position := by
  obtain ⟨U,hu⟩ := N.ordinary_selection H
  have h : U.Replayed (Audience.empty C D) N.position := by
    refine ⟨hu,fun _ _ _ => Audience.free _ _,?_⟩
    intro v t i s ht M c hc hm R hr
    exact False.elim hr
  exact ⟨U,U.complete H h,h⟩

end Sites.Selection

end Holant.Pauli

