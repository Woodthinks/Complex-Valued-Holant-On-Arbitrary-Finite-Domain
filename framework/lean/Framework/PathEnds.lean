import Framework.EqualityRank

/-! Treat identity gates as relations between edge names. Each equivalence class has zero or two surviving data ends. The proof combines the class rank bound with incidence counting. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FreeLoops
open Equalities

variable {S H E : Type}
abbrev Ends (S H E : Type) := S ⊕ H × Bool ≃ E × Bool

variable (p : Ends S H E)
def left (j : H) := (p (.inr (j,false))).1
def right (j : H) := (p (.inr (j,true))).1
abbrev Component := Class (left p) (right p)
abbrev project := cl (left p) (right p)
def land (i : S) : Component p := project p (p (.inl i)).1

variable (c : Component p)
abbrev EndsAt := {i : S // land p i=c}
abbrev Edges := Fiber (left p) (right p) c
abbrev Identities := Rules (left p) (right p) c

theorem lands (j : H) (t : Bool) : project p (p (.inr (j,t))).1=project p (left p j) := by
  cases t with
  | false => rfl
  | true => exact (same (left p) (right p) j).symm

variable [Fintype S] [Fintype H] [Fintype E]
open scoped Classical

theorem incidence :
    Fintype.card (EndsAt p c) + Fintype.card (Identities p c)*2=Fintype.card (Edges p c)*2 := by
  let w := fun i : E × Bool => if project p i.1=c then (1:ℕ) else 0
  have h := p.sum_comp w
  rw [Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  simp only [w,Fintype.sum_bool,lands,Finset.sum_add_distrib] at h
  simp only [Finset.sum_boole,Nat.cast_id] at h
  simp only [EndsAt,Identities,Edges,Rules,Fiber,Fintype.card_subtype,mul_comm _ 2]
  rw [two_mul,two_mul]
  exact h

theorem dichotomy :
    Fintype.card (EndsAt p c)=0 ∨ Fintype.card (EndsAt p c)=2 := by
  have t := incidence p c
  have r := rank (left p) (right p) c
  change Fintype.card (Edges p c) ≤ Fintype.card (Identities p c)+1 at r
  omega

end Holant.Framework.FreeLoops
