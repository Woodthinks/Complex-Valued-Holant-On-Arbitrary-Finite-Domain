import Holant.MachineTM2

/-! Subtree simulation with an explicit primitive cost bound. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.TM
open Turing
open scoped Classical
variable {K L S : Type} [Fintype L] {p : L → Command K L S}

theorem loc_of_mem {a : Command K L S} (h : a ∈ scope p) (v : S) :
    loc p a v = some (.inl (⟨a,h⟩,v)) := by
  rw [loc,state,dite_eq_left h]
  rfl

variable [Fintype K] [Fintype S] [DecidableEq K]
variable (p : L → Command K L S) (r : K → ℕ) (l : L) (v₀ : S)
variable (ε : Bool) (A : Answer) (s : Store)

theorem segment (hr : Function.Injective r) (q : Command K L S) (hq : q ∈ scope p)
    (v : S) (t : K → Word) :
    ∃ n ≤ steps q, (program p r l v₀ ε).Path A (loc p q v) (load r s t)
      (target p (TM2.stepAux q v t)) (load r s (TM2.stepAux q v t).stk) n := by
  induction q generalizing v t with
  | push k f q ih =>
    have h := child hq (b := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,hn,e⟩ := ih h v (Function.update t k (f v :: t k))
    rw [steps,loc_of_mem hq,TM2.stepAux]
    refine ⟨1+n,Nat.add_le_add_left hn _,.step ?_ e⟩
    change (1,loc p q v,(load r s t).put (r k) (f v :: load r s t (r k))) = _
    rw [load_at hr,load_update hr]
    rfl
  | peek k f q ih =>
    have h := child hq (b := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,hn,e⟩ := ih h (f v (t k).head?) t
    rw [steps,loc_of_mem hq,TM2.stepAux]
    refine ⟨1+n,Nat.add_le_add_left hn _,.step ?_ e⟩
    change (1,loc p q (f v (load r s t (r k)).head?),load r s t) = _
    rw [load_at hr]
    rfl
  | pop k f q ih =>
    have h := child hq (b := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,hn,e⟩ := ih h (f v (t k).head?) (Function.update t k (t k).tail)
    rw [steps,loc_of_mem hq,TM2.stepAux]
    let w : Label p := .inr (k,state p q (f v (t k).head?))
    refine ⟨1+(1+n),by omega,.step (l' := some w) (s' := load r s t) ?_ (.step ?_ e)⟩
    · change (1,some (Sum.inr (k,state p q (f v (load r s t (r k)).head?)) : Label p),load r s t) = _
      rw [load_at hr]
      rfl
    change (1,loc p q (f v (t k).head?),(load r s t).put (r k) (load r s t (r k)).tail) = _
    rw [load_at hr,load_update hr]
    rfl
  | load f q ih =>
    have h := child hq (b := q) (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    obtain ⟨n,hn,e⟩ := ih h (f v) t
    rw [steps,loc_of_mem hq,TM2.stepAux]
    exact ⟨1+n,Nat.add_le_add_left hn _,.step rfl e⟩
  | branch f a b iha ihb =>
    rw [steps,loc_of_mem hq,TM2.stepAux]
    cases e : f v with
    | true =>
      have h := child hq (b := a) (by
        rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
      obtain ⟨n,hn,m⟩ := iha h v t
      refine ⟨1+n,by omega,.step ?_ m⟩
      change (1,if f v then loc p a v else loc p b v,load r s t) = _
      rw [e,ite_eq_left rfl]
      rfl
    | false =>
      have h := child hq (b := b) (by
        rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
      obtain ⟨n,hn,m⟩ := ihb h v t
      refine ⟨1+n,by omega,.step ?_ m⟩
      change (1,if f v then loc p a v else loc p b v,load r s t) = _
      rw [e,ite_eq_right Bool.false_ne_true]
      rfl
  | goto f =>
    rw [steps,loc_of_mem hq,TM2.stepAux]
    exact ⟨1,le_rfl,.step (c := 1) rfl .nil⟩
  | halt =>
    rw [steps,loc_of_mem hq,TM2.stepAux]
    exact ⟨1,le_rfl,.step (c := 1) rfl .nil⟩

end Holant.Oracle.TM
