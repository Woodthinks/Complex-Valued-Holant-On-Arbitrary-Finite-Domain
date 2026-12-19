import Holant.MachineAssess
import Holant.ClassicalLocal

/-!
# Bounded-scope constraints

A local test is compiled on a full row. Searching a local constraint
only enumerates the listed sort values; each partial choice is filled
with the current pins. The scope may contain duplicate names.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema}
variable {d m : ℕ} {n : X → ℕ} {v : ∀ x, Row (S x).D} {p : ∀ x, Pins (S x).D}
variable {cs : ∀ x, Fin (n x) → Constraint (S x).D} {c : ∀ x, Constraint (S x).D}

structure TestAccess (enc : X → Word) (S : X → Schema)
    (c : ∀ x, Constraint (S x).D) : Prop where
  test : Checkable enc S (fun x => (c x).test)
  query : Searchable enc S (fun x => (c x).query)

structure Constraints (enc : X → Word) (S : X → Schema) {n : X → ℕ}
    (cs : ∀ x, Fin (n x) → Constraint (S x).D) : Prop where
  count : Counts enc n
  get : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    TestAccess code (fun y => S (r y)) (fun y => cs (r y) (i y))

theorem TestAccess.read (t : TestAccess enc S c) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    TestAccess code (fun y => S (r y)) (fun y => c (r y)) where
  test s v hs := t.test (r ∘ s) v (hr.read s hs)
  query s v hs := t.query (r ∘ s) v (hr.read s hs)

theorem Constraints.read (t : Constraints enc S cs) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Constraints code (fun y => S (r y)) (fun y => cs (r y)) where
  count := t.count.read r hr
  get s i hs := t.get (r ∘ s) i (hr.read _ hs)

theorem Schema.choices_length (S : Schema) (h : S.width d) (z : Row S.D) (is : List S.I) :
    (Constraint.choices S.L z is).length ≤ (d+1)^is.length := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [Constraint.choices,List.length_cons,pow_succ,List.length_flatMap]
    simp only [List.length_map]
    rw [List.map_const',List.sum_replicate_nat,mul_comm]
    exact Nat.mul_le_mul ih ((h i).1.trans (Nat.le_succ _))

namespace Catalogued
variable (g : Catalogued enc S d)
include g

theorem fill (hp : Tape enc (fun x => (S x).pins) p)
    (hv : Tape enc (fun x => (S x).row) v) :
    Tape enc (fun x => (S x).row) (fun x => Constraint.fill (p x) (v x)) := by
  apply g.row
  intro Y code r i hr hi
  have h := g.read r hr
  exact (h.pin (hp.read _ hr) hi).getD (h.cell (hv.read _ hr) hi)

theorem universal (hv : Tape enc (fun x => (S x).row) v) :
    TestAccess enc S (fun x => Constraint.universal (v x)) where
  test := fun _ _ _ _ => Known.const _ true
  query r _ hr hp := ((g.read r hr).fill hp (hv.read _ hr)).some

theorem view {K : X → Type} {r : ∀ x, Cache (S x).D (K x)}
    (h : Tape enc (fun x => (S x).cert) (fun x => (r x).support)) :
    TestAccess enc S (fun x => Constraint.view (S x).L (r x)) where
  test := by
    have a : Searchable enc S (fun x => Learning.offline (S x).L (r x).support) := g.searchable h
    intro Y code y v hy hv
    exact a.test g y v hy hv
  query := g.searchable h

variable {is : ∀ x, List (S x).I} (hv : Tape enc (fun x => (S x).row) v)
variable (hi : Tape enc (fun x => Tape.array (S x).name) is)
variable (hm : ∀ x, (is x).length ≤ m)
include hv hi hm

theorem scopeValues :
    Tape enc (fun x => Tape.array (S x).row)
      (fun x => Constraint.choices (S x).L (v x) (is x)) := by
  refine hi.suffixes (fun x => Constraint.choices (S x).L (v x)) hv.singleton ?_
    ((PolyCost.const _ ((d+1)^m)).array g.span) ?_
  · intro Y code r i s hr hj _ ht
    simp only [Constraint.choices]
    apply ((g.read r hr).letters hj).flatMap
    intro Z src q a hq ha
    apply (ht.read q hq).map
    intro W inp w z hw hz
    have b := hq.read w hw
    exact (g.read (r ∘ q ∘ w) (hr.read _ b)).update hz (hj.read _ b) (ha.read _ hw)
  · intro x k _
    apply Tape.array_bound _ _ _ (fun z _ => (S x).row_bound (g.narrow x) z)
    exact ((S x).choices_length (g.narrow x) _ _).trans
      (Nat.pow_le_pow_right (by omega) ((List.drop_sublist _ _).length_le.trans (hm x)))

theorem bounded {t : ∀ x, Row (S x).D → Bool} (h : Checkable enc S t) :
    TestAccess enc S (fun x => Constraint.bounded (S x).L (v x) (is x) (t x)) where
  test := @h
  query := by
    intro Y code r p hr hp
    have q := (g.scopeValues hv hi hm).read r hr
    have b := q.map (b := fun y => (S (r y)).row) (f := fun y => Constraint.fill (p y))
      (fun s _ hs hu => (g.read (r ∘ s) (hr.read _ hs)).fill (hp.read _ hs) hu)
    exact b.find (fun s _ hs => h (r ∘ s) _ (hr.read _ hs))

end Catalogued
end Holant.Oracle
