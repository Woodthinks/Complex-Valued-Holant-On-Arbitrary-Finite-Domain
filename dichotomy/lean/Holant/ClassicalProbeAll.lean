import Holant.ClassicalProbeModels

/-!
# A single decomposition for every admissible local context

Taking the union before choosing maximal registers gives one choice
which works simultaneously for all places and all covers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}

def observers (N : Sites S I B) (f : ∀ v, Config (Local I B v) → ℂ) (n : ℕ) (Z : Set ℂ)
    (R : ∀ p, Placement α D (B p)) : Audience α D where
  ctx P := {T | ∃ A, N.Observes f n Z A R ∧ T ∈ A.ctx P}

namespace Observes

variable (h : N.Observes f n Z A R)

include h in
theorem accepts {X : Type} {P : Placement α D X} {T : Replay.System α D}
    (ht : T ∈ A.ctx P) : T ∈ (N.observers f n Z R).ctx P := ⟨A,h,ht⟩

include h in
theorem take_one {X : Type} {P : Placement α D X} {M : Op X}
    (hm : (N.observers f n Z R).single P M) : A.single P M :=
  fun W hw => hm W (h.accepts hw)

include h in
theorem take_two {X : Type} {P : Placement α D X} {M : Op (X × X)}
    (hm : (N.observers f n Z R).double P M) : A.double P M :=
  fun W hw => hm W (h.accepts hw)

theorem gather (N : Sites S I B) (f : ∀ v, Config (Local I B v) → ℂ) (n : ℕ) (Z : Set ℂ)
    (R : ∀ p, Placement α D (B p)) : N.Observes f n Z (N.observers f n Z R) R where
  read := by
    rintro v i W ⟨A,ha,hw⟩
    obtain ⟨T,ht,he,hg⟩ := ha.read v i W hw
    refine ⟨T,ht,he,fun j => ?_⟩
    obtain ⟨U,hu,hh⟩ := hg j
    exact ⟨U,ha.accepts hu,hh⟩
  full := by
    rintro p W ⟨A,ha,hw⟩
    exact ha.full p W hw
  along := by
    intro t
    constructor
    · rintro M hM W ⟨A,ha,hw⟩
      exact (ha.along t).one (ha.take_one hM) W hw
    rintro M hM W ⟨A,ha,hw⟩
    exact (ha.along t).two (ha.take_two hM) W hw
  back := by
    intro t
    constructor
    · rintro M hM W ⟨A,ha,hw⟩
      exact (ha.back t).one (ha.take_one hM) W hw
    rintro M hM W ⟨A,ha,hw⟩
    exact (ha.back t).two (ha.take_two hM) W hw

end Observes

variable [DecidableEq D] [Nonempty D]

namespace Selection

theorem replay_at (W : N.Selection) (H : Physical S) (hf : N.Prepared f n Z)
    (ha : N.Observes f n Z A R) (h : W.Qualified A R) : W.ReplayedAt A R f := by
  have hs (v : V) : Slot.Array.Supports A (fun i => R ⟨v,i⟩) (W.E v) (f v) :=
    Mass.available_branches (P := N.P v) (K := fun i => N.active ⟨v,i⟩)
      H (hf.available v) (fun i => (h ⟨v,i⟩).1) (hf.supports v) (hf.spectra v)
      (fun i => hf.width ⟨v,i⟩) (hf.arity v) (hf.volume v) (ha.read v)
  refine ⟨h,hs,fun v => ?_⟩
  have hi : Fintype.card (W.Positions v) ≤ n := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun i _ => (W.item ⟨v,i⟩).capacity)).trans (hf.slots v)
  exact Mass.available_cuts (W.grids v) (P := N.P v) (K := fun i => N.active ⟨v,i⟩)
    H (hf.available v) (fun i => (h ⟨v,i⟩).1) (fun i => (W.item ⟨v,i⟩).gates)
    (hf.supports v) (hs v) (hf.spectra v) (fun i => hf.width ⟨v,i⟩)
    (hf.arity v) (hf.volume v) (hf.square v) hi (ha.read v)
    (fun i s => ((h ⟨v,i⟩).2.1.all (Grid.allowed_test (h ⟨v,i⟩).1.toRegisterAt) s).2)

theorem universal (H : Physical S) (hf : N.Prepared f n Z)
    (R : ∀ p, Placement α D (B p)) :
    ∃ W : N.Selection, W.CompleteAt f ∧ W.ReplayedAt (N.observers f n Z R) R f := by
  have ha := Observes.gather N f n Z R
  have hh (p : Σ v, I v) : (N.observers f n Z R).single (R p) (N.active p) := by
    obtain ⟨v,t⟩ := p
    exact Mass.available_support (K := fun i => N.active ⟨v,i⟩)
      (hf.supports v) (hf.spectra v) (ha.read v) t
  obtain ⟨W,hW⟩ := N.selection H hh ha.full ha.along ha.back
  have hw := W.replay_at H hf ha hW
  exact ⟨W,W.completeAt H hf hw,hw⟩

end Selection

end Sites

end Holant.Pauli

