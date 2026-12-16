import Holant.CookReference

/-! A permutation on all original wires and one new directed cycle
visiting every guard in vertex order. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire.Fibre
open Oracle Holant.Cook.Directed

def circuit (G : TwoWire Bool) : Equiv.Perm (Fin G.n × Option Bool) where
  toFun p := match p.2 with
    | none => (finRotate G.n p.1,none)
    | some b => ((G.wire (p.1,b)).1, some (G.wire (p.1,b)).2)
  invFun p := match p.2 with
    | none => ((finRotate G.n).symm p.1,none)
    | some b => ((G.wire.symm (p.1,b)).1, some (G.wire.symm (p.1,b)).2)
  left_inv := by rintro ⟨i,_|b⟩ <;> simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv := by rintro ⟨i,_|b⟩ <;> simp only [Equiv.apply_symm_apply,Prod.mk.eta]

def attach (G : TwoWire Bool) : Directed.Net triple Bool where
  n := G.n
  label := G.label
  wire _ := circuit G

theorem next_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    by_cases h : i.val+1 < m+1
    · rw [ite_eq_left h,finRotate_of_lt (Nat.lt_of_succ_lt_succ h)]
    · obtain rfl : i = Fin.last m := Fin.ext (by simp; omega)
      simp

theorem available {X : Type} {G : X → TwoWire Bool} {ε : Bool} {ok : Answer → Prop}
    {enc : X → Word} (h : TwoWire.Available ε ok enc G) :
    Directed.Available ε ok enc (fun x => attach (G x)) := by
  let n := fun x => (G x).n
  refine ⟨h.order,h.tag,?_,?_⟩
  · rintro _ (_|b)
    · have u := (Unary.index (ε := ε) (ok := ok) enc n).add (.const _ 1)
      apply ((u.lt (h.order.atBase n)).choose u (.const _ 0)).cong
      intro y
      exact (next_val y.2).symm
    · exact h.next b
  · rintro _ (_|b)
    · exact Known.const _ (none : Option Bool)
    · exact (h.side b).map some

theorem const_cycle {n : ℕ} {D : Type} (x : Fin n → D)
    (h : ∀ i, x i = x (finRotate n i)) (i j : Fin n) : x i = x j := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have e (k : Fin (m+1)) : x k = x 0 := by
      induction k using Fin.induction with
      | zero => rfl
      | succ t ih =>
        have v := h t.castSucc
        rw [finRotate_of_lt (show t.castSucc.val < m from t.isLt)] at v
        exact v.symm.trans ih
    exact (e i).trans (e j).symm

end Holant.Cook.TwoWire.Fibre
