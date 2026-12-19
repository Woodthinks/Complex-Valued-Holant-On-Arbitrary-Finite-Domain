import Holant.MachineTour
import Holant.MachineTables
import Holant.MachineLoops

/-!
# Access to individual cycles and steps

The length computation counts distinct reachable wire names. Each
membership or minimality test searches at most one full traversal.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Orbit

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {n : X → ℕ}

structure Indexed (enc : X → Word) {n : X → ℕ} (π : ∀ x, Equiv.Perm (Fin (n x))) : Prop where
  length : Counts enc n
  next : Counts (atIndex enc n) (fun x => (π x.1 x.2).val)

namespace Indexed
variable {π : ∀ x, Equiv.Perm (Fin (n x))} (g : Indexed enc π)
include g

theorem read (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Indexed code (fun y => π (r y)) where
  length := g.length.read _ hr
  next := g.next.read (fun y : Range (fun z => n (r z)) => ⟨r y.1,y.2⟩)
    ((hr.atBase (fun y => n (r y))).field (Unary.index _ _))

variable {i j : ∀ x, Fin (n x)} (hi : Counts enc (fun x => (i x).val))

include hi in
theorem advance {m : X → ℕ} (hm : Counts enc m) :
    Counts enc (fun x => ((⇑(π x))^[m x] (i x)).val) :=
  Unary.follow (fun x => π x) g.length g.next id i (.identity _) hi hm

include hi in
theorem reachable (hj : Counts enc (fun x => (j x).val)) :
    Tests enc (fun x => j x ∈ cycle (π x) (i x)) := by
  let e := Index.ordinal n
  have t := (g.read Sigma.fst e.origin).advance (i := fun y => i y.1)
    (hi.atBase n) (Unary.index enc n)
  have a := e.any (p := fun x w => ((⇑(π x))^[w.val] (i x)).val = (j x).val) g.length
    (t.eq (hj.atBase n))
  exact a.iff fun x => by simp [cycle,Fin.ext_iff]

include hi in
theorem period :
    Counts enc (fun x => Function.minimalPeriod (π x) (i x)) := by
  have a := (g.read Sigma.fst (Builds.base enc n)).reachable
    (i := fun y => i y.1) (j := fun y => y.2) (hi.atBase n) (Unary.index enc n)
  apply (Unary.count (fun x j => j ∈ cycle (π x) (i x)) g.length a).cong
  intro x
  rw [show Finset.univ.filter (fun j => j ∈ cycle (π x) (i x)) = cycle (π x) (i x)
      by ext; simp,cycle_card]

include hi in
theorem minimal : Tests enc (fun x => first (π x) (i x)) := by
  let e := Index.ordinal n
  have t := (g.read Sigma.fst e.origin).advance (i := fun y => i y.1)
    (hi.atBase n) (Unary.index enc n)
  exact (e.all (p := fun x j => i x ≤ (⇑(π x))^[j.val] (i x)) g.length
    ((hi.atBase n).le t)).decide

theorem roots :
    Tests (atIndex enc n) (fun x => first (π x.1) x.2) :=
  (g.read Sigma.fst (Builds.base enc n)).minimal (i := fun y => y.2) (Unary.index enc n)

theorem count : Counts enc (fun x => Tour.count (π x)) :=
  Orbit.size_program g.length g.roots

variable {a : ∀ x, Fin (Tour.count (π x))} (ha : Counts enc (fun x => (a x).val))
include ha

theorem seed :
    Counts enc (fun x => (Tour.seed (π x) (a x)).val) :=
  Orbit.select_program (p := fun x => first (π x)) g.length g.roots id a (Builds.identity enc) ha

theorem size :
    Counts enc (fun x => steps (π x) (a x) + 1) :=
  (g.period (i := fun x => Tour.seed (π x) (a x)) (g.seed ha)).cong (fun _ => (size_eq _ _).symm)

theorem position {t : ∀ x, Fin (steps (π x) (a x)+1)} (ht : Counts enc (fun x => (t x).val)) :
    Counts enc (fun x => (flatten (π x) ⟨a x,t x⟩).val) :=
  g.advance (i := fun x => Tour.seed (π x) (a x)) (g.seed ha) ht

end Indexed
end Holant.Oracle.Tour
