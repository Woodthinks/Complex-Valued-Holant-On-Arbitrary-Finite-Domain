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

def openData : Visits X b d K last.val where
  initial := D.initial (p.position 0)
  options i := if h : i.val < last.val then
    D.options (p.position ⟨i.val,by omega⟩) (p.position ⟨i.val+1,by omega⟩)
    else D.initial (p.position last)
  enter := D.enter (p.position 0)
  action i := if h : i.val < last.val then
    D.action (p.position ⟨i.val,by omega⟩) (p.position ⟨i.val+1,by omega⟩)
    else D.enter (p.position last)

omit [Field K] [DecidableEq K] in
theorem openData_initial : (D.openData p last).initial = (D.data p).initial := rfl

omit [Field K] [DecidableEq K] in
theorem openData_real_option (i : Fin last.val) :
    (D.openData p last).options i.castSucc =
      D.options (p.position ⟨i.val,by omega⟩) (p.position ⟨i.val+1,by omega⟩) := by
  simp [openData,i.isLt]

omit [Field K] [DecidableEq K] in
theorem openData_last_option :
    (D.openData p last).options (Fin.last last.val) = D.initial (p.position last) := by
  simp [openData]

theorem openData_names_agree (i : Fin (p.steps+2)) (before : i.val ≤ last.val) :
    ((D.data p).schedule.run).names i =
      ((D.openData p last).schedule.run).names ⟨i.val,show i.val < last.val + 2 by omega⟩ := by
  let P := (D.data p).schedule.run
  let Q := (D.openData p last).schedule.run
  have left : last.val ≤ P.steps := by simp [P,Schedule.run,Visits.schedule]
  have right : last.val ≤ Q.steps := by simp [Q,Schedule.run,Visits.schedule,openData]
  have initial : P.initial = Q.initial := rfl
  have next (k : ℕ) (hk : k < last.val) (a : Key b d K) :
      P.next ⟨k,hk.trans_le left⟩ a = Q.next ⟨k,hk.trans_le right⟩ a := by
    have hp : k < p.steps := by omega
    change (D.options (p.position ⟨k,by omega⟩)
      (p.position (finRotate _ ⟨k,by omega⟩))).filterMap (attach a) =
      ((D.openData p last).options (Fin.castSucc ⟨k,hk⟩)).filterMap (attach a)
    rw [D.openData_real_option p last]
    rw [show finRotate (p.steps+1) (⟨k,by omega⟩ : Fin (p.steps+1)) = ⟨k+1,by omega⟩ from by
      rw [finRotate_of_lt hp]]
  exact Plan.names_agree_through P Q last.val left right initial next i
    ⟨i.val,show i.val < last.val + 2 by omega⟩ rfl before

end Holant.Oracle.Transfer.Local
