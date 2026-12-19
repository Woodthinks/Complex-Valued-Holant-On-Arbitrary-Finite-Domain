import Holant.MachineWitness

/-! Compiling search access into a reusable certified table of transitions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum Stage

namespace Stage
variable {ι : Type} {D : ι → Type}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (L : Learning.Catalog D) (m : ℕ) (q : Search D) (s : Row D)

def check (l : List (Row D)) : Except (List (Table D)) (List (Row D)) :=
  match Learning.assess L m q s l with
  | .ok fs => .error fs
  | .error y => .ok (y :: l)

theorem check_exact (n : ℕ) (l : List (Row D)) :
    Iter.result [] (Iter.run (check L m q s) l n) = Learning.rounds L m q s n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Iter.succ,Learning.rounds]
    unfold check
    cases Learning.assess L m q s l with
    | ok _ => rfl
    | error y => exact ih _

theorem check_length {n : ℕ} {l : List (Row D)}
    (he : Iter.run (check L m q s) [] n = .ok l) : l.length = n := by
  refine Iter.invariant (fun k v => v.length = k) rfl ?_ he
  intro k a b ha hb
  unfold check at hb
  split at hb
  · contradiction
  · cases hb; exact congrArg Nat.succ ha

end Stage

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {q : ∀ x, Search (S x).D} {u : ∀ x, Row (S x).D}
variable {v w : ∀ x, List (Table (S x).D)} {l : ∀ x, List (Row (S x).D)}

theorem Catalogued.checks (h : Catalogued enc S d)
    (hv : Tape enc (fun x => Tape.array (S x).table) v)
    (hw : Tape enc (fun x => Tape.array (S x).table) w)
    (hl : Tape enc (fun x => Tape.array (S x).row) l) :
    Tape enc (fun x => Tape.array (Tape.pair (S x).table (S x).row))
      (fun x => Learning.checks (v x) (w x) (l x)) := by
  apply hv.flatMap
  intro Y code r a hr ha
  apply (hw.read r hr).flatMap
  intro Z src s b hs hb
  have j := hr.read s hs
  apply (hl.read (r ∘ s) j).map
  intro W input t y ht hy
  have k := j.read t ht
  exact (hb.read t ht).of_pair
    ((h.read (r ∘ s ∘ t) k).act (ha.read _ (hs.read t ht)) hy)

theorem Checkable.failure {t : ∀ x, Row (S x).D → Bool} (a : Checkable enc S t)
    (h : Catalogued enc S d) (hv : Tape enc (fun x => Tape.array (S x).table) v)
    (hw : Tape enc (fun x => Tape.array (S x).table) w)
    (hl : Tape enc (fun x => Tape.array (S x).row) l) :
    Tape enc (fun x => Tape.opt (S x).row)
      (fun x => Learning.failure (t x) (v x) (w x) (l x)) := by
  have z := (h.checks hv hw hl).find (p := fun x b => !(t x (act b.1 b.2)))
    (fun r _ hr hb => (a r _ hr ((h.read r hr).act hb.fst hb.snd)).map Bool.not)
  exact z.mapOption (fun _ _ _ hb => hb.snd)

namespace Searchable
variable (a : Searchable enc S q) (h : Catalogued enc S d) (m : ℕ)
variable (hu : Tape enc (fun x => (S x).row) u)
include a h

include hu in
theorem assess (hl : Tape enc (fun x => Tape.array (S x).row) l) :
    Tape enc (fun x => Tape.err (S x).row (Tape.array (S x).table))
      (fun x => Learning.assess (S x).L m (q x) (u x) (l x)) := by
  let E := fun x => Learning.sampleQuery (S x).L m (q x) (u x) (l x)
  have b : Searchable enc (fun x => (S x).entries) E := a.sampleQuery h m hu hl
  have p := h.proposals (t := E) @b
  have t : Checkable enc S (fun x => Learning.memberTest (q x)) := a.test h
  have z := t.failure h p (b.witness h.entries) (hu.cons hl)
  apply z.splitOption
  · intro Y code r hr he
    exact ((p.read r hr).ok _).cong (fun y => by dsimp only [Learning.assess]; erw [he y])
  · intro Y code r v _ hv he
    exact (hv.error _).cong (fun y => by dsimp only [Learning.assess]; erw [he y])

include hu in
theorem rounds :
    Tape enc (fun x => Tape.array (S x).table)
      (fun x => Learning.rounds (S x).L m (q x) (u x) (Learning.fuel (S x).D m) []) := by
  simp only [← Stage.check_exact]
  refine Tape.loop (fun x => Stage.check (S x).L m (q x) (u x)) (h.fuel m)
    (Tape.nil _ (fun x => (S x).row)) (Tape.nil _ _) ?_
    ((h.fuel m).size.array h.span) ?_
  · intro Y code r v hr hv
    have b : Searchable code (fun y => S (r y)) (fun y => q (r y)) := a.read r hr
    apply (b.assess (h.read r hr) m (hu.read _ hr) hv).splitExcept
    · intro Z src s w hs hw he
      exact ((hw.cons (hv.read s hs)).ok _).cong (fun z => by simp only [Stage.check,he])
    · intro Z src s w _ hw he
      exact (hw.error _).cong (fun z => by simp only [Stage.check,he])
  · intro x k hk v he
    exact Tape.array_bound _ _ ((Stage.check_length _ _ _ _ he).le.trans hk)
      (fun y _ => (S x).row_bound (h.narrow x) y)

theorem compile : Tape enc (fun x => (S x).cert)
    (fun x => Learning.compile (S x).L m (q x)) := by
  apply (a id _ (.identity _) h.emptyPins).splitOption
  · intro Y code r _ he
    dsimp only [id_eq] at he
    simp only [Learning.compile,he]
    exact (Tape.none _ _).build.field (Tape.nil _ _).build
  · intro Y code r v hr hv he
    have b : Searchable code (fun y => S (r y)) (fun y => q (r y)) := a.read r hr
    dsimp only [id_eq] at he
    simp only [Learning.compile,he]
    exact hv.some.build.field (b.rounds (h.read r hr) m hv).build

end Searchable
end Holant.Oracle
