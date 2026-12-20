import Holant.MachineRouteOpenData
import Holant.MachineRoutePrefixCompare

/-! Close an open physical prefix with its own final anchor. The extra
anchor is after every catalog needed to bound the original prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Transfer.Local
open Oracle.Routing Oracle.Tour
open scoped Classical

variable {X I K : Type} [Field K] [DecidableEq K] {n b d : ℕ}
  (D : Local X I n b d K) (p : Tour.Path n) (last : Fin (p.steps+1))

def cyclePosition (i : Fin (p.steps+2)) : End n :=
  if h : i.val < p.steps+1 then p.position ⟨i.val,h⟩ else p.position 0

theorem cyclePosition_cast (k : Fin (p.steps+1)) :
    cyclePosition p k.castSucc = p.position k := by simp [cyclePosition,k.isLt]

theorem cyclePosition_succ (k : Fin (p.steps+1)) :
    cyclePosition p k.succ = p.position (finRotate _ k) := by
  by_cases h : k.val < p.steps
  · simp [cyclePosition,show k.val+1 < p.steps+1 by omega,finRotate_of_lt h]
  · have eq : k = Fin.last p.steps := Fin.ext (show k.val = p.steps by omega)
    subst k
    simp [cyclePosition]

theorem cyclePosition_last : cyclePosition p (Fin.last (p.steps+1)) = p.position 0 := by
  simp [cyclePosition]

/-- Append an anchor after all cyclic visits, including the return
visit. This changes no prefix of the original schedule. -/
def cycleOpenData : Visits X b d K (p.steps+1) where
  initial := D.initial (p.position 0)
  options i := if h : i.val < p.steps+1 then
    D.options (p.position ⟨i.val,h⟩) (p.position (finRotate _ ⟨i.val,h⟩))
    else D.initial (p.position 0)
  enter := D.enter (p.position 0)
  action i := if h : i.val < p.steps+1 then
    D.action (p.position ⟨i.val,h⟩) (p.position (finRotate _ ⟨i.val,h⟩))
    else D.enter (p.position 0)

theorem cycleOpenData_names_agree (i : Fin (p.steps+2)) :
    ((D.data p).schedule.run).names i =
      ((D.cycleOpenData p).schedule.run).names ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ := by
  let P := (D.data p).schedule.run
  let Q := (D.cycleOpenData p).schedule.run
  have left : p.steps+1 ≤ P.steps := by simp [P,Schedule.run,Visits.schedule]
  have right : p.steps+1 ≤ Q.steps := by simp [Q,Schedule.run,Visits.schedule,cycleOpenData]
  have initial : P.initial = Q.initial := rfl
  have next (k : ℕ) (hk : k < p.steps+1) (a : Key b d K) :
      P.next ⟨k,hk.trans_le left⟩ a = Q.next ⟨k,hk.trans_le right⟩ a := by
    change (D.options (p.position ⟨k,hk⟩) (p.position (finRotate _ ⟨k,hk⟩))).filterMap (attach a) = _
    simp [Q,Schedule.run,Visits.schedule,cycleOpenData,hk]
  exact Plan.names_agree_through P Q (p.steps+1) left right initial next i
    ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ rfl (Nat.le_of_lt_succ i.isLt)

end Holant.Oracle.Transfer.Local
