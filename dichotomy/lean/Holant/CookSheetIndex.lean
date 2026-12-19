import Holant.CookSheets
import Holant.CoverProgram

/-! Unary programs for the two permutations, including the last element
of every cyclic block. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Sheets
open Oracle Routing
open scoped Classical

section Indices
variable (t : Task)

theorem num (b : Bool) (z : Half t) : (number t (b,z)).val =
    (halfNo t z).val + half t * b.toNat := by cases b <;> rfl

theorem half_num (i : Fin t.n) (z : Row t) : (halfNo t (i,z)).val =
    (rowNo t z).val + row t * i.val := rfl

theorem row_num (j : Fin t.n) (k : Fin (slots t)) : (rowNo t (j,k)).val =
    k.val + slots t * j.val := rfl

theorem cross_num (s : Sheet t) : (number t (cross t s)).val =
    if s.2.2.2.val < base t then (number t s).val else
      (s.2.2.2.val + slots t * s.2.1.val) + row t * s.2.2.1.val +
        half t * (turn t s.2.1 s.2.2.1 s.1).toNat := by
  rcases s with ⟨b,i,j,k⟩
  by_cases e : k.val < base t <;> simp [cross,e,num,half_num,row_num]

theorem chain_num (s : Sheet t) : (number t (chain t s)).val =
    if s.1 then ((halfNo t s.2).val + 1) % half t + half t
    else ((rowNo t s.2.2).val + 1) % row t + row t * s.2.1.val := by
  rcases s with ⟨_|_,i,z⟩
  · change (number t (false,i,cycle (rowNo t) z)).val = _
    rw [num,half_num]
    simp only [cycle,Equiv.trans_apply,Equiv.apply_symm_apply,rotate_val,Bool.toNat_false,
      Nat.mul_zero,Nat.add_zero,Bool.false_eq_true,ite_false]
  · change (number t (true,cycle (halfNo t) (i,z))).val = _
    rw [num]
    simp only [cycle,Equiv.trans_apply,Equiv.apply_symm_apply,rotate_val,Bool.toNat_true,
      Nat.mul_one,ite_true]

end Indices

section Programs
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {t : X → Task}

theorem buildGap (h : Explicit ε ok enc t) :
    Unary ε ok enc (fun x => gap (t x)) :=
  h.vertices.mul (h.vertices.add (.const _ 2))

theorem buildSlots (h : Explicit ε ok enc t) :
    Unary ε ok enc (fun x => slots (t x)) :=
  (h.vertices.add (.const _ 2)).add (h.vertices.mul (buildGap h))

theorem buildOrder (h : Explicit ε ok enc t) :
    Unary ε ok enc (fun x => order (t x)) :=
  (Unary.const enc 2).mul (h.vertices.mul (h.vertices.mul (buildSlots h)))

variable {Y : Type} {code : Y → Word} (a : Y → X)
variable (p : (y : Y) → Fin (order (t (a y))))

def decode (y : Y) : Sheet (t (a y)) := (number (t (a y))).symm (p y)

theorem decoded (h : Explicit ε ok enc t)
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hp : Unary ε ok code (fun y => (p y).val)) :
    Known ε ok code (fun y => (decode a p y).1) ∧
    Unary ε ok code (fun y => (decode a p y).2.1.val) ∧
    Unary ε ok code (fun y => (decode a p y).2.2.1.val) ∧
    Unary ε ok code (fun y => (decode a p y).2.2.2.val) := by
  have hn : Unary ε ok code (fun y => (t (a y)).n) := ha.compose (h.vertices.pullback a)
  have hs : Unary ε ok code (fun y => slots (t (a y))) := ha.compose ((buildSlots h).pullback a)
  have hr := hn.mul hs
  have hh := hn.mul hr
  have q := hp.mod hh
  have z := q.mod hr
  refine ⟨?_,q.div hr,z.div hs,z.mod hs⟩
  have small : Unary ε ok code (fun y => (finProdFinEquiv.symm
      (show Fin (2 * half (t (a y))) from p y)).1.val) := hp.div hh
  exact (Unary.asFin small).map Diagram.loopNo.symm

theorem buildCross (h : Explicit ε ok enc t)
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hp : Unary ε ok code (fun y => (p y).val)) :
    Unary ε ok code (fun y => ((instanceCover (t (a y))).π (p y)).val) := by
  obtain ⟨hb,hi,hj,hk⟩ := decoded a p h ha hp
  have test := h.forbidden a (fun y => (decode a p y).2.1) (fun y => (decode a p y).2.2.1)
    ha hi hj
  have mac := (test.map₂ hb (fun e b => if e then b else !b)).number Bool.toNat
  have hn : Unary ε ok code (fun y => (t (a y)).n) := ha.compose (h.vertices.pullback a)
  have hs : Unary ε ok code (fun y => slots (t (a y))) := ha.compose ((buildSlots h).pullback a)
  have hr := hn.mul hs
  have hh := hn.mul hr
  have alt := ((hk.add (hs.mul hi)).add (hr.mul hj)).add (hh.mul mac)
  apply ((hk.lt (hn.add (.const _ 2))).choose hp alt).cong
  intro y
  change _ = (number _ (cross _ (decode a p y))).val
  rw [cross_num]
  dsimp only [decode]
  rw [Equiv.apply_symm_apply]
  rfl

theorem buildChain (h : Explicit ε ok enc t)
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hp : Unary ε ok code (fun y => (p y).val)) :
    Unary ε ok code (fun y => (number _ (chain _ (decode a p y))).val) := by
  obtain ⟨hb,hi,hj,hk⟩ := decoded a p h ha hp
  have hn : Unary ε ok code (fun y => (t (a y)).n) := ha.compose (h.vertices.pullback a)
  have hs : Unary ε ok code (fun y => slots (t (a y))) := ha.compose ((buildSlots h).pullback a)
  have hr := hn.mul hs
  have hh := hn.mul hr
  have z := hk.add (hs.mul hj)
  have w := z.add (hr.mul hi)
  have real := ((z.add (.const _ 1)).mod hr).add (hr.mul hi)
  have anchor := ((w.add (.const _ 1)).mod hh).add hh
  apply ((hb.map (fun b => b = true)).choose anchor real).cong
  intro y
  rw [chain_num]
  rfl

theorem programmable (h : Explicit ε ok enc t) :
    CoverFamily ε ok enc (fun x => instanceCover (t x)) := by
  let n := fun x => order (t x)
  have ha := Builds.base (ε := ε) (ok := ok) enc n
  have hp := Unary.index (ε := ε) (ok := ok) enc n
  have hc := buildCross Sigma.fst (fun y : Range n => y.2) h ha hp
  refine ⟨buildOrder h,hc,?_⟩
  have e := buildChain Sigma.fst
    (fun y : Range n => (instanceCover (t y.1)).π y.2) h ha hc
  apply e.cong
  intro y
  let u := t y.1
  exact congrArg (fun s => (number u (chain u s)).val)
    ((number u).symm_apply_apply (cross u ((number u).symm y.2)))

end Programs

end Holant.Cook.Sheets
