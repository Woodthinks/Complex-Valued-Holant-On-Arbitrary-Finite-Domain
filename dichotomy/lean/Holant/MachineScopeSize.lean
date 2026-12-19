import Holant.MachineNumbering

/-!
# Effective scopes of mixed register tensors

Dropping the coordinates of cardinality one suffices to bound the
number of active ports. A frame need not have bounded arity.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Quadratic.Mixed Polar
attribute [local instance] portFinite portGroup portDecidable

theorem active_count {I : Type} (c : I → ℕ) (h : ∀ i, 0 < c i) (l : List I) :
    (l.filter (fun i => decide (1 < c i))).length < (l.map c).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases t : 1 < c i
    · simp only [List.filter_cons,decide_eq_true t,ite_true,List.length_cons]
      have : 2*(l.map c).prod ≤ c i*(l.map c).prod := Nat.mul_le_mul_right _ t
      omega
    · have e : c i = 1 := Nat.le_antisymm (Nat.le_of_not_lt t) (h i)
      simp [e,ih]

namespace RegisterFrame
variable {L K : Type} [Field K] {d b : ℕ} (F : Quadratic.Mixed.Frame L K d b)
def wire (a : Fin F.v) (j : Fin (F.r a)) := (F.p ⟨a,j⟩).1
def scope (a : Fin F.v) :=
  ((List.finRange (F.r a)).filter fun j =>
    decide (1 < Fintype.card (F.D (wire F a j)))).map (wire F a)

theorem length (a : Fin F.v) : (scope F a).length ≤ b := by
  let c := fun j => Fintype.card (F.D (wire F a j))
  have t := active_count c (fun _ => Fintype.card_pos) (List.finRange (F.r a))
  rw [← List.prod_toFinset _ (List.nodup_finRange _),
    show (List.finRange (F.r a)).toFinset = Finset.univ by ext; simp] at t
  unfold scope
  rw [List.length_map]
  apply t.le.trans
  have q := F.hb a
  rw [Fintype.card_pi] at q
  exact q

def factor (a : Fin F.v) : Factor F.D K where
  value x := F.ket a (read F.p x a)
  regular := by
    obtain ⟨_,h⟩ := F.chart a
    exact (Regular.of_chart h).pull (linear F.p a)
  scope := scope F a
  depends := by
    intro x y h
    apply congrArg (F.ket a)
    funext j
    by_cases e : 1 < Fintype.card (F.D (wire F a j))
    · exact h _ (List.mem_map.mpr ⟨j,by simp [e],rfl⟩)
    have : Subsingleton (F.D (wire F a j)) := Fintype.card_le_one_iff_subsingleton.mp
      (Nat.le_of_not_lt e)
    exact Subsingleton.elim (x (wire F a j)) (y (wire F a j))

end RegisterFrame
end Holant.Oracle
