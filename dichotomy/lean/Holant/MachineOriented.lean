import Holant.MachinePairing

/-! Reading each wire and each local pair once in the chosen orientation.
The orientation of the input pair may be arbitrary. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour.Pairing
open scoped Classical
variable {n : ℕ} (P : Pairing n)
def chosen (s : End n) : Prop := P.root s < P.root (flip s)

@[simp] theorem chosen_flip (s : End n) : P.chosen (flip s) ↔ ¬P.chosen s := by
  rw [chosen,flip_flip,chosen,not_lt]
  exact ⟨LT.lt.le,fun h => lt_of_le_of_ne h (P.distinct_roots s).symm⟩

theorem chosen_advance (s : End n) : P.chosen (P.advance s) ↔ P.chosen s := by
  have h := P.root_next (flip (P.advance s))
  rw [turn] at h
  rw [chosen,chosen,root_next,← h]

theorem chosen_join (s : End n) : P.chosen (P.join s) ↔ ¬P.chosen s := by
  have h := P.chosen_flip (P.advance s)
  rw [chosen_advance] at h
  exact (show flip (P.advance s) = P.join s from flip_flip _).symm ▸ h

def lead (i : Fin n) : End n := if P.chosen (i,false) then (i,false) else (i,true)
@[simp] theorem lead_fst (i : Fin n) : (P.lead i).1 = i := by unfold lead; split <;> rfl

theorem leads (i : Fin n) : P.chosen (P.lead i) := by
  unfold lead
  split
  · assumption
  · exact (P.chosen_flip (i,false)).mpr ‹_›

theorem lead_eq {s : End n} (h : P.chosen s) : P.lead s.1 = s := by
  rcases s with ⟨i,b⟩
  cases b
  · exact ite_eq_left h
  · exact ite_eq_right ((P.chosen_flip (i,false)).mp h)

theorem lead_unique {s t : End n} (hs : P.chosen s) (ht : P.chosen t)
    (e : s.1 = t.1) : s = t := by
  calc
    s = P.lead s.1 := (P.lead_eq hs).symm
    _ = P.lead t.1 := congrArg _ e
    _ = t := P.lead_eq ht

def cycleMap : Equiv.Perm (Fin n) := by
  refine Equiv.ofBijective (fun i => (P.advance (P.lead i)).1) (Finite.injective_iff_bijective.mp ?_)
  intro i j e
  have h := P.advance.injective (P.lead_unique
    ((P.chosen_advance _).mpr (P.leads i)) ((P.chosen_advance _).mpr (P.leads j)) e)
  simpa only [lead_fst] using congrArg Prod.fst h

theorem lead_next (i : Fin n) : P.lead (P.cycleMap i) = P.advance (P.lead i) :=
  P.lead_eq ((P.chosen_advance _).mpr (P.leads i))

variable (q : End n → Prop) (hq : ∀ s, q (P.join s) ↔ ¬q s)
def select (i : Fin n) := if q (P.lead i) then P.lead i else P.join (P.lead i)

def origin (s : End n) := if P.chosen s then s.1 else (P.join s).1

theorem origin_select (i : Fin n) : P.origin (P.select q i) = i := by
  unfold select origin
  split <;> simp [P.chosen_join,P.leads,P.twice]

include hq
theorem select_origin (s : End n) (h : q s) : P.select q (P.origin s) = s := by
  unfold origin select
  split
  · next g => rw [P.lead_eq g,ite_eq_left h]
  · next g => rw [P.lead_eq ((P.chosen_join s).mpr g),ite_eq_right (by simp [hq,h]),P.twice]

def enumerate : Fin n ≃ {s // q s} where
  toFun i := ⟨P.select q i,by unfold select; split; assumption; exact (hq _).mpr ‹_›⟩
  invFun s := P.origin s.val
  left_inv := P.origin_select q
  right_inv s := Subtype.ext (P.select_origin q hq s.val s.property)

end Holant.Oracle.Tour.Pairing
