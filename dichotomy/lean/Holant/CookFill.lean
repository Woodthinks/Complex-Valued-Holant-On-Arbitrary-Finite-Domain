import Holant.CookTableau

/-! The inverse map from valid tableaux to accepting witnesses. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open Oracle

/-- The count of assignments satisfying a predicate. -/
def models {X : Type} [Fintype X] (P : X → Prop) : ℕ := by
  classical
  exact Fintype.card {x // P x}

theorem models_equiv {X Y : Type} [Fintype X] [Fintype Y] {p : X → Prop} {q : Y → Prop}
    (e : {x // p x} ≃ {y // q y}) : models p = models q := by
  classical
  exact Fintype.card_congr e

namespace Tableau
variable (v : Verifier) (x : Word)

def origin : Fin (rows v x) := ⟨0,Nat.succ_pos _⟩
def first : Fin (cols v x) := ⟨0,Nat.succ_pos _⟩

def pos (i : Fin (v.length.eval x.length)) : Fin (cols v x) :=
  ⟨i.val,by unfold cols capacity; omega⟩

def cert : v.machine.Index := ⟨2,by omega⟩

def guess (B : Board v x) : Witness v x :=
  fun i => (current v (B (origin v x,pos v x i)) (cert v)).2

theorem guess_fill (w : Witness v x) : guess v x (fill v x w) = w := by
  funext i
  have e := congrFun (row_init v x w i.val) (cert v)
  change ((row v x w 0).data (cert v) i.val).2 = _
  change (row v x w 0).data (cert v) i.val = _ at e
  rw [e]
  simp [initialBank,cert,cell]

variable {v x} {B : Board v x}

theorem valid.initial_data (h : valid v x B) (p : Fin (cols v x)) :
    current v (B (origin v x,p)) =
      fun i => (row v x (guess v x B) 0).data i p.val := by
  rw [row_init]
  obtain ⟨_,h₁,h₂⟩ := (h (origin v x,p) (origin v x,p)).initial rfl
  by_cases live : p.val < v.length.eval x.length
  · obtain ⟨b,hb⟩ := h₁ live
    have hg : guess v x B ⟨p.val,live⟩ = b := by
      change (current v (B (origin v x,p)) (cert v)).2 = b
      rw [hb]
      rfl
    have hl : p.val < (List.ofFn (guess v x B)).length := by simpa
    rw [hb,List.getElem?_eq_getElem hl,List.getElem_ofFn,hg]
  · have hl : (List.ofFn (guess v x B)).length ≤ p.val := by simpa using Nat.le_of_not_gt live
    rw [h₂ live,List.getElem?_eq_none hl]

theorem valid.reconstruct (h : valid v x B) (t : Fin (rows v x))
    (hs : (B (t,first v x)).2.1 = (row v x (guess v x B) t.val).shared)
    (hd : ∀ p, current v (B (t,p)) =
      fun i => (row v x (guess v x B) t.val).data i p.val) (p : Fin (cols v x)) :
    B (t,p) = fill v x (guess v x B) (t,p) := by
  have here := h (t,p) (t,p)
  have top := h (t,p) (t,first v x)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (hd p) ?_))))
  · apply Bool.eq_iff_iff.mpr
    change _ ↔ decide (p.val = 0) = true
    rw [decide_eq_true_iff]
    exact here.flag
  · exact (top.shared rfl).trans hs
  · exact (top.head rfl rfl).trans (hd (first v x))
  · let q : Fin (cols v x) := ⟨p.val-1,by omega⟩
    exact ((h (t,p) (t,q)).prev rfl rfl).trans (hd q)
  · by_cases he : p.val = capacity v x
    · rw [here.boundary he]
      funext i
      exact (outside v x (guess v x B) t.val (p.val+1) (by omega) i).symm
    · have hp : p.val < capacity v x + 1 := p.isLt
      let q : Fin (cols v x) := ⟨p.val+1,by unfold cols; omega⟩
      exact ((h (t,p) (t,q)).next rfl rfl).trans (hd q)

theorem valid.unique (h : valid v x B) : B = fill v x (guess v x B) := by
  have per_row (t : ℕ) (ht : t < rows v x) (p : Fin (cols v x)) :
      B (⟨t,ht⟩,p) = fill v x (guess v x B) (⟨t,ht⟩,p) := by
    induction t generalizing p with
    | zero =>
      apply h.reconstruct
      · exact ((h (origin v x,first v x) (origin v x,first v x)).initial rfl).1
      · exact h.initial_data
    | succ t ih =>
      let l : Fin (rows v x) := ⟨t,by omega⟩
      let r : Fin (rows v x) := ⟨t+1,ht⟩
      apply h.reconstruct
      · have hs := (h (l,first v x) (r,first v x)).control rfl rfl
        rw [ih l.isLt] at hs
        exact hs.trans (row_next v x (guess v x B) t).symm
      · intro q
        have hq := h (l,q) (r,q)
        by_cases e : q.val = capacity v x
        · have hb := (h (r,q) (r,q)).padding e
          apply hb.trans
          funext i
          exact (outside v x (guess v x B) (t+1) q.val e.ge i).symm
        have hd := hq.data rfl rfl e
        rw [ih l.isLt] at hd
        apply hd.trans
        have hi : q.val < capacity v x + 1 := q.isLt
        funext i
        exact (row_data v x (guess v x B) t q.val (by omega) i).symm
  funext i
  exact per_row _ i.1.isLt i.2

theorem valid.accepts (h : valid v x B) : Accept v x (guess v x B) := by
  let last : Fin (rows v x) := ⟨v.time.eval x.length,Nat.lt_succ_self _⟩
  have e := (h (last,first v x) (last,first v x)).output rfl rfl
  rw [h.unique] at e
  exact (row_last v x (guess v x B)).mp e

variable (v x)

def correspondence : {B // valid v x B} ≃ {w // Accept v x w} where
  toFun B := ⟨guess v x B.val,B.property.accepts⟩
  invFun w := ⟨fill v x w.val,fill_valid v x w.val w.property⟩
  left_inv B := Subtype.ext B.property.unique.symm
  right_inv w := Subtype.ext (guess_fill v x w.val)

theorem parsimonious : models (valid v x) = count v x := by
  classical
  rw [models_equiv (correspondence v x)]
  exact Fintype.card_subtype (Accept v x)

end Tableau
end Holant.Cook
