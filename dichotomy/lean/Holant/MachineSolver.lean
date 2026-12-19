import Holant.MachineRetryProgram

/-!
# Polynomial time search for conjunctions of bounded width

Induction is on the fixed width bound. The number of sorts, the
number of constraints, and the lengths of the names vary with the input.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

theorem Programmable.increase {lower : Learning.Solver} (h : Programmable lower) :
    Programmable (Learning.increase lower) := by
  intro X enc S E e d n Q g hn f
  have m := hn.add (.const _ 1)
  have q := (Family.independent f g m).solveStages (g.joins hn) (g.copies m) h
  constructor
  · exact Family.tests f m
  · intro Y code r p hr hp
    have z := (g.read r hr).samePins (m.read _ hr) hp
    dsimp only [Learning.increase]
    apply (q.ask r _ hr z).bind
    intro Z src t v ht hv
    apply Tape.ok
    apply hv.mapOption
    intro W inp w u hw hu
    have j := (hr.read t ht).read w hw
    exact (g.read (r ∘ t ∘ w) j).readCopy (m.read _ j) hu (i := fun _ => 0) (.const _ 0)

theorem Programmable.solve (m : ℕ) : Programmable (Learning.solve m) := by
  induction m with
  | zero => exact Programmable.base
  | succ m ih => exact Programmable.increase ih

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} {n : X → ℕ}
variable {t : ∀ x, Fin (n x+1) → Row (S x).D → Bool}
variable {q : ∀ x, Fin (n x+1) → Search (S x).D}

theorem Catalogued.conjunction (g : Catalogued enc S d) (m : ℕ) (hn : Counts enc n)
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y)+1)),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Searchable code (fun y => S (r y)) (fun y => q (r y) (i y)))
    (ht : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y)+1)),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Checkable code (fun y => S (r y)) (fun y => t (r y) (i y))) :
    Searchable enc S (fun x => Learning.conjunction m (S x).L (t x) (q x)) := by
  let Q := fun x i => Learning.raw (t x i) (q x i)
  have b : Family enc S (fun _ => (Empty.elim : Empty → Word)) Q :=
    fun r i hr hi => Searchable.raw (hs r i hr hi) (ht r i hr hi)
  intro Y code r p hr hp
  exact (Programmable.solve m (e := fun _ => (Empty.elim : Empty → Word)) Q g hn @b).extract r p hr hp

end Holant.Oracle
