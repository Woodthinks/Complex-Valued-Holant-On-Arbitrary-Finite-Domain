import Holant.LinearProgram

/-! Constructing the input to the common-support solver. -/
set_option autoImplicit false
namespace Holant.Oracle.LP
open Encoding
variable {X : Type} {enc : X → Word} {ε : Bool} {ok : Answer → Prop}

theorem coded {z : X → ℤ} (h : Signed ε ok enc z) :
    Builds ε ok enc (fun x => integer (z x)) := by
  have c : Binary ε ok enc (fun x =>
      if z x < 0 then (-(z x)).toNat + (-(z x)).toNat - 1
      else (z x).toNat + (z x).toNat) :=
    (h.lt (.const _ 0)).binary ((h.2.add h.2).sub (.const _ 1)) (h.1.add h.1)
  apply c.congr
  intro x
  simp only [integer]
  apply congrArg Nat.bits
  cases z x with
  | ofNat n =>
    rw [show Equiv.intEquivNat (.ofNat n) = 2*n from rfl]
    change (if (n : ℤ) < 0 then _ else _) = _
    rw [ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg n))]
    exact (two_mul n).symm
  | negSucc n =>
    rw [show Equiv.intEquivNat (.negSucc n) = 2*n+1 from rfl]
    split <;> omega

theorem record_eq (l : List Word) :
    ((l.map fun w => true :: push w []).flatten ++ [false]) = records l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,List.append_assoc,ih,records,List.cons_append,
      ← push_append,List.nil_append]

theorem rows {n : X → ℕ} (f : (x : X) → Fin (n x) → Word) (hn : Unary ε ok enc n)
    (hf : Builds ε ok (atIndex enc n) (fun y => f y.1 y.2)) :
    Builds ε ok enc (fun x => array (f x)) := by
  have e := Builds.collect (fun x i => true :: push (f x i) []) hn
    ((Builds.const _ [true]).append (hf.field (.const _ [])))
  apply (e.append (.const _ [false])).congr
  intro x
  change (List.ofFn ((fun w => true :: push w []) ∘ f x)).flatten ++ [false] = _
  rw [← List.map_ofFn,record_eq]
  rfl

structure Provided (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (d : X → System) : Prop where
  row : Unary ε ok enc (fun x => (d x).rows)
  col : Unary ε ok enc (fun x => (d x).cols)
  rhs : Signed ε ok (atIndex enc (fun x => (d x).rows)) (fun y => (d y.1).rhs y.2)
  mat : Signed ε ok (atIndex (atIndex enc (fun x => (d x).rows))
    (fun y => (d y.1).cols)) (fun y => (d y.1.1).coeff y.1.2 y.2)

namespace Provided
variable {d : X → System} (h : Provided ε ok enc d)
include h

theorem input : Builds ε ok enc (fun x => (d x).input) := by
  refine h.row.field (h.col.field (Builds.field ?_ ?_))
  · apply rows _ h.row
    apply rows _ (h.col.read Sigma.fst (.first _ _))
    exact coded h.mat
  exact rows _ h.row (coded h.rhs)

theorem solve (s : Solver) : Builds ε ok enc (fun x => result (s.solve (d x))) :=
  s.run.read d h.input

theorem feasible (s : Solver) : Known ε ok enc (fun x => ∃ y, (d x).Feasible y) := by
  apply ((h.solve s).head.map (fun a => a = some true)).iff
  intro x
  rw [← s.exists_iff]
  cases s.solve (d x) <;> simp [result]

end Provided
end Holant.Oracle.LP
