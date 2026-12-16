import Holant.CookAvailable
import Holant.CookLinks

/-! Construction of all mixed-moment graphs with a fixed number of
nested polynomial-length loops and a fixed finite sum. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.PairModel
open Oracle
open scoped Classical

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {t : X → Task}

theorem atom_program (i j a b : (x : X) → Vertex (t x))
    (hi : Unary ε ok enc (fun x => (i x).val))
    (hj : Unary ε ok enc (fun x => (j x).val))
    (ha : Unary ε ok enc (fun x => (a x).val))
    (hb : Unary ε ok enc (fun x => (b x).val)) :
    Unary ε ok enc (fun x => atom (a x) (b x) (i x,j x)) := by
  have eq := ((hi.eq ha).and (hj.eq hb)).iff
    (Q := fun x => (i x,j x) = (a x,b x))
    (by intro x; rw [Prod.ext_iff,Fin.ext_iff,Fin.ext_iff])
  exact eq.choose (.const _ 1) (.const _ 0)

theorem links_program (h : Explicit ε ok enc t) (i j : (x : X) → Vertex (t x))
    (hi : Unary ε ok enc (fun x => (i x).val))
    (hj : Unary ε ok enc (fun x => (j x).val)) (c : Sensor) :
    Unary ε ok enc (fun x => links (t x) c (i x,j x)) := by
  let n := fun x => (t x).n
  let a := fun x => left (t x)
  let b := fun x => right (t x)
  let p := fun y : Range n => point (t y.1) y.2
  have u := (Unary.index (ε := ε) (ok := ok) enc n).add (.const _ 2)
  have line := atom_program (ε := ε) (ok := ok) (enc := atIndex enc n) (t := fun y : Range n => t y.1)
    (fun y => i y.1) (fun y => j y.1) p
  cases c <;> simp only [links, Finset.sum_apply]
  · exact atom_program (t := t) i j a a hi hj (.const _ 0) (.const _ 0)
  · exact atom_program (t := t) i j b b hi hj (.const _ 1) (.const _ 1)
  · exact atom_program (t := t) i j a b hi hj (.const _ 0) (.const _ 1)
  · exact Unary.sum (fun x k => atom (point (t x) k) (point (t x) k) (i x,j x))
      h.vertices (line p (hi.atBase n) (hj.atBase n) u u)
  · exact Unary.sum (fun x k => atom (point (t x) k) (a x) (i x,j x))
      h.vertices (line (fun y => a y.1) (hi.atBase n) (hj.atBase n) u (.const _ 0))
  · exact Unary.sum (fun x k => atom (point (t x) k) (b x) (i x,j x))
      h.vertices (line (fun y => b y.1) (hi.atBase n) (hj.atBase n) u (.const _ 1))
  · refine Unary.square_sum (fun x e => pairLinks (t x) e (i x,j x)) h.vertices ?_
    intro Y code d p q hd hp hq
    let l := fun y => a (d y)
    let r := fun y => point (t (d y)) (p y)
    let s := fun y => point (t (d y)) (q y)
    have edge := atom_program (ε := ε) (ok := ok) (enc := code) (t := fun y => t (d y))
      (fun y => i (d y)) (fun y => j (d y))
    have Z : Unary ε ok code (fun _ => 0) := .const _ 0
    have I := hi.read d hd
    have J := hj.read d hd
    have R := hp.add (.const _ 2)
    have S := hq.add (.const _ 2)
    apply ((h.forbidden d p q hd hp hq).choose
      ((edge r s I J R S).add (edge l l I J Z Z))
      ((edge r l I J R Z).add (edge s l I J S Z))).cong
    intro y
    unfold pairLinks
    split <;> rfl

theorem available (h : Explicit ε ok enc t) (k : X → Sensor → ℕ)
    (hk : ∀ c, Unary ε ok enc (fun x => k x c)) :
    MultiGraph.Available ε ok enc (fun x => graph (t x) (k x)) := by
  refine ⟨h.vertices.add (.const _ 2),?_⟩
  intro Y code d i j hd hi hj
  simp only [graph, Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
  exact Unary.sum_fixed (f := fun y c => k (d y) c * links (t (d y)) c (i y,j y))
    (fun c => ((hk c).read d hd).mul (links_program (h.read d hd) i j hi hj c))

end Holant.Cook.PairModel
