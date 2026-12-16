import Holant.MachineScan
import Holant.MachineOrbitColor

/-! Index programs for permutation orbits and retained slots. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding
open scoped Classical

variable {X Y : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {code : Y → Word} {n : X → ℕ} {m : Y → ℕ}

theorem Unary.follow (f : (x : X) → Fin (n x) → Fin (n x)) (hn : Unary ε ok enc n)
    (hf : Unary ε ok (atIndex enc n) (fun y => (f y.1 y.2).val))
    (a : Y → X) (i : (y : Y) → Fin (n (a y))) (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) (hm : Unary ε ok code m) :
    Unary ε ok code (fun y => ((f (a y))^[m y] (i y)).val) := by
  let v := fun y j => (f (a y))^[j] (i y)
  refine Builds.scan (fun y j => unary (v y j).val) hm hi ?_ (hn.read a ha).size ?_
  · intro Z input b k _ hb _ hs
    apply (hf.read (fun z => ⟨a (b z),v (b z) (k z)⟩) ((ha.read b hb).field hs)).cong
    intro z
    rw [show v (b z) (k z+1) = f (a (b z)) (v (b z) (k z)) from
      Function.iterate_succ_apply' _ _ _]
  · intro y j _
    simp only [unary,List.length_replicate]
    exact (v y j).isLt.le

theorem Unary.count (q : (x : X) → Fin (n x) → Prop) [∀ x, DecidablePred (q x)]
    (hn : Unary ε ok enc n)
    (hq : Known ε ok (atIndex enc n) (fun y => q y.1 y.2)) :
    Unary ε ok enc (fun x => (Finset.univ.filter (q x)).card) := by
  apply (Unary.sum (fun x i => if q x i then 1 else 0) hn
    (hq.choose (.const _ 1) (.const _ 0))).cong
  intro x
  rw [Finset.sum_boole,Nat.cast_id]

theorem Known.allFin (q : (x : X) → Fin (n x) → Prop) (hn : Unary ε ok enc n)
    (hq : Known ε ok (atIndex enc n) (fun y => q y.1 y.2)) :
    Known ε ok enc (fun x => ∀ i, q x i) := by
  apply (Unary.count (fun x i => ¬q x i) hn hq.not).zero.iff
  intro x
  simp [Finset.filter_eq_empty_iff]

namespace Orbit
variable {p : (x : X) → Fin (n x) → Bool}
variable (hn : Unary ε ok enc n) (hp : Known ε ok (atIndex enc n) (fun y => p y.1 y.2))
include hn hp

theorem size_program :
    Unary ε ok enc (fun x => size (p x)) := by
  apply (Unary.count (fun x i => p x i = true) hn (hp.map (· = true))).cong
  intro x
  rw [size,Fintype.card_subtype]

theorem rank_program (a : Y → X) (i : (y : Y) → Fin (n (a y)))
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) :
    Unary ε ok code (fun y => rank (p (a y)) (i y)) := by
  let r := fun y => n (a y)
  have j := Unary.index (ε := ε) (ok := ok) code r
  have t := hp.read (fun s : Range r => ⟨a s.1,s.2⟩) ((ha.atBase r).field j)
  exact Unary.count (fun y k => p (a y) k = true ∧ k.val < (i y).val) (hn.read a ha)
    ((t.map (· = true)).and (j.lt (hi.atBase r)))

theorem select_program (a : Y → X) (i : (y : Y) → Fin (size (p (a y))))
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) :
    Unary ε ok code (fun y => ((index (p (a y))).symm (i y)).val.val) := by
  let r := fun y => n (a y)
  let hit := fun y j => p (a y) j = true ∧ rank (p (a y)) j = (i y).val
  let b := fun s : Range r => a s.1
  have j := Unary.index (ε := ε) (ok := ok) code r
  have t := hp.read (fun s : Range r => ⟨a s.1,s.2⟩) ((ha.atBase r).field j)
  have m := rank_program hn hp b (fun s => s.2) (ha.atBase r) j
  have check : Known ε ok (atIndex code r) (fun s => hit s.1 s.2) :=
    (t.map (· = true)).and (m.eq (hi.atBase r))
  apply (Unary.sum (fun y k => if hit y k then k.val else 0) (hn.read a ha)
    (check.choose j (.const _ 0))).cong
  intro y
  let u := (index (p (a y))).symm (i y)
  rw [Finset.sum_eq_single_of_mem u.val (Finset.mem_univ _)]
  · exact ite_eq_left ⟨u.property,congrArg Fin.val (Equiv.apply_symm_apply (index (p (a y))) (i y))⟩
  · intro k _ hk
    refine ite_eq_right (fun e => hk ?_)
    let q : Kept (p (a y)) := ⟨k,e.1⟩
    have eq : index (p (a y)) q = i y := Fin.ext e.2
    have eu : q = u := (index (p (a y))).injective (eq.trans (Equiv.apply_symm_apply _ _).symm)
    exact congrArg Subtype.val eu

end Orbit
end Holant.Oracle
