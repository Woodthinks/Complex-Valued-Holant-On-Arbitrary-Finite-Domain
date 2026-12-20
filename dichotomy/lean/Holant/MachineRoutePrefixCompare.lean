import Holant.MachineCyclePathPrefix
import Holant.MachineRouteEmptyPrefix

/-! A route and its truncated physical history enumerate exactly the
same keys until the truncation point. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Transfer.Local
open Oracle.Routing Oracle.Tour
open scoped Classical

variable {X I K : Type} [Field K] [DecidableEq K] {n b d : ℕ}
  (D : Local X I n b d K) (p : Tour.Path n) (last : Fin (p.steps+1))

theorem prefix_names_agree (i : Fin (p.steps+2)) (before : i.val ≤ last.val) :
    ((D.data p).schedule.run).names i =
      ((D.data (p.prefix last)).schedule.run).names
        ⟨i.val,show i.val < last.val + 2 by omega⟩ := by
  let P := (D.data p).schedule.run
  let Q := (D.data (p.prefix last)).schedule.run
  have left : last.val ≤ P.steps := by simp [P,Schedule.run,Visits.schedule]
  have right : last.val ≤ Q.steps := by simp [Q,Schedule.run,Visits.schedule,Tour.Path.prefix]
  have initial : P.initial = Q.initial := by simp [P,Q,Schedule.run,Visits.schedule,Local.data,Tour.Path.prefix]
  have next (k : ℕ) (hk : k < last.val) (a : Key b d K) :
      P.next ⟨k,hk.trans_le left⟩ a = Q.next ⟨k,hk.trans_le right⟩ a := by
    have hp : k < p.steps := by omega
    have hq : k < (p.prefix last).steps := by simpa [Tour.Path.prefix] using hk
    change (D.options (p.position ⟨k,by omega⟩)
      (p.position (finRotate _ ⟨k,by omega⟩))).filterMap (attach a) =
      (D.options ((p.prefix last).position ⟨k,by omega⟩)
        ((p.prefix last).position (finRotate _ ⟨k,by omega⟩))).filterMap (attach a)
    have leftRotate : finRotate (p.steps+1) (⟨k,by omega⟩ : Fin (p.steps+1)) =
        ⟨k+1,by omega⟩ := by
      rw [finRotate_of_lt hp]
    have rightRotate : finRotate ((p.prefix last).steps+1)
        (⟨k,by omega⟩ : Fin ((p.prefix last).steps+1)) = ⟨k+1,by omega⟩ := by
      rw [finRotate_of_lt hq]
    rw [leftRotate,rightRotate]
    rfl
  exact Plan.names_agree_through P Q last.val left right initial next i
    ⟨i.val,show i.val < last.val + 2 by omega⟩ rfl before

end Holant.Oracle.Transfer.Local
