import Holant.MachineFieldPresentation
import Holant.MachineSelect
import Holant.MachineTape

/-!
# Testing structure constants on finite vectors

Both vector coordinates and the entries of the multiplication tensor
are indexed by fixed powers of the ground-field enumeration.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Extension
variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K} {n : ℕ}
variable [∀ x, Field (K x)]

def tables (e : Index K) (n : ℕ) : Index (fun x => Table n (K x)) :=
  (e.power n).pair (((e.power n).power n).power n)

abbrev VectorItem (enc : X → Word) {K : X → Type} (e : Index K) (u : ∀ x, Vec n (K x)) :=
  (e.power n).Item false (fun _ => True) enc u

abbrev TableItem (enc : X → Word) {K : X → Type} (e : Index K) (t : ∀ x, Table n (K x)) :=
  (tables e n).Item false (fun _ => True) enc t

variable {u v : ∀ x, Vec n (K x)} {t : ∀ x, Table n (K x)}
variable (g : e.RingOps false (fun _ => True) enc)
include g

theorem clock (n : ℕ) : (tables e n).Clock false (fun _ => True) enc :=
  Index.pair_clock (Index.power_clock g.clock _)
    (Index.power_clock (Index.power_clock (Index.power_clock g.clock _) _) _)

theorem unit (h : TableItem enc e t) : VectorItem enc e (fun x => (t x).1) :=
  ((Index.pair_item (e := e.power n)
    (Index.power_clock (Index.power_clock (Index.power_clock g.clock _) _) _) t).mp h).1

theorem term (h : TableItem enc e t) (i j k : Fin n) :
    e.Item false (fun _ => True) enc (fun x => (t x).2 i j k) := by
  have a := Index.power_clock g.clock n
  have c := Index.power_clock a n
  have q := ((Index.pair_item (e := e.power n) (Index.power_clock c n) t).mp h).2
  have r := (Index.power_item c _).mp q i
  have s := (Index.power_item a _).mp r j
  exact (Index.power_item g.clock _).mp s k

theorem zero (n : ℕ) : VectorItem enc e (fun x => (0 : Vec n (K x))) :=
  (Index.power_item g.clock _).mpr (fun _ => g.zero)

theorem plus (a : VectorItem enc e u) (b : VectorItem enc e v) :
    VectorItem enc e (fun x => u x + v x) :=
  (Index.power_item g.clock _).mpr (fun i =>
    g.add ((Index.power_item g.clock _).mp a i) ((Index.power_item g.clock _).mp b i))

theorem smul {r : ∀ x, K x} (c : e.Item false (fun _ => True) enc r) (a : VectorItem enc e u) :
    VectorItem enc e (fun x => r x • u x) :=
  (Index.power_item g.clock _).mpr (fun i => g.mul c ((Index.power_item g.clock _).mp a i))

theorem times (h : TableItem enc e t) (a : VectorItem enc e u) (b : VectorItem enc e v) :
    VectorItem enc e (fun x => product (t x) (u x) (v x)) := by
  apply (Index.power_item g.clock _).mpr
  intro k
  apply g.sum_fixed
  intro i
  apply g.sum_fixed
  intro j
  exact g.mul (g.mul ((Index.power_item g.clock _).mp a i)
    ((Index.power_item g.clock _).mp b j)) (term g h i j k)

end Holant.Oracle.Extension
