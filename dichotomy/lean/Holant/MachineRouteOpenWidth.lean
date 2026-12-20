import Holant.MachineRouteCycleOpenData
import Holant.ClassicalRouteRegroupedPanel

/-! Transfer a physical open-passage bound to every original route
prefix covered by that passage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Transfer.Local
open Pauli Pauli.Route Oracle.Tour Oracle.Routing
open scoped Classical

variable {α D X Y I O K : Type} [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle α} {S : Set (Cook.Directed.Gate G D)}
  [CommRing O] [Field K] [DecidableEq K] {n b d : ℕ}
  {φ : O →+* ℂ} {ρ : O →+* K}
  (T : Local Y I n b d K) (p : Oracle.Tour.Path n) (last : Fin (p.steps+1))
  {C : Visits X b d ℂ last.val}
  (P : Passage S φ ρ C (T.openData p last)) (m : P.Local) (H : Pauli.Physical S)

include H
include m in
theorem openData_original_prefix_width (i : Fin (p.steps+2)) (before : i.val ≤ last.val) :
    ((T.data p).schedule.run.names i).length ≤ b*b*d^4 := by
  rw [T.openData_names_agree p last i before]
  exact m.prefix_width H ⟨i.val,by omega⟩

/-- Open physical histories cover every proper prefix; a closed history
covers the final return step. -/
theorem limited_of_open_and_closed (g : Guide n b)
    (short : ∀ p : Oracle.Tour.Path n, p.Proper → g.Permits p →
      ∀ i : Fin (p.steps+1),
      ∃ (C : Visits X b d ℂ i.val) (P : Passage S φ ρ C (T.openData p i)), P.Local)
    (closed : ∀ p : Oracle.Tour.Path n, p.Proper → g.Permits p →
      ∃ (C : Visits X b d ℂ p.steps) (P : Passage S φ ρ C (T.data p)), P.Local) :
    T.Limited g (b*b*d^4) := by
  intro p proper permits i
  have ibound : i.val < p.steps + 2 := i.isLt
  by_cases h : i.val ≤ p.steps
  · let last : Fin (p.steps+1) := ⟨i.val,by omega⟩
    obtain ⟨C,P,m⟩ := short p proper permits last
    exact T.openData_original_prefix_width p last P m H i (by simp [last])
  · have final : i = Fin.last (p.steps+1) := Fin.ext (show i.val = p.steps + 1 by omega)
    subst i
    obtain ⟨C,P,m⟩ := closed p proper permits
    exact m.prefix_width H (Fin.last (p.steps+1))

/-- One physical open passage containing the complete cycle bounds every
original prefix, including the final return. -/
theorem cycleOpenData_original_prefix_width
    {C' : Visits X b d ℂ (p.steps+1)}
    (P' : Passage S φ ρ C' (T.cycleOpenData p)) (m' : P'.Local)
    (i : Fin (p.steps+2)) :
    ((T.data p).schedule.run.names i).length ≤ b*b*d^4 := by
  rw [T.cycleOpenData_names_agree p i]
  exact m'.prefix_width H ⟨i.val,by omega⟩

/-- Empty menus make every later prefix empty. Only prefixes whose
initial and preceding local menus are populated require a physical
passage. -/
theorem limited_of_nonempty_prefix_passages (g : Guide n b)
    (short : ∀ p : Oracle.Tour.Path n, p.Proper → g.Permits p →
      ∀ last : Fin (p.steps+1), (T.data p).initial ≠ [] →
      (∀ k : Fin last.val,(T.data p).schedule.options ⟨k.val,by simp [Visits.schedule]; omega⟩ ≠ []) →
      ∃ (C : Visits X b d ℂ last.val) (P : Passage S φ ρ C (T.openData p last)), P.Local)
    (cycle : ∀ p : Oracle.Tour.Path n, p.Proper → g.Permits p →
      (T.data p).initial ≠ [] → (∀ k,(T.data p).schedule.options k ≠ []) →
      ∃ (C : Visits X b d ℂ (p.steps+1)) (P : Passage S φ ρ C (T.cycleOpenData p)), P.Local) :
    T.Limited g (b*b*d^4) := by
  intro p proper permits i
  have ibound : i.val < p.steps + 2 := i.isLt
  let R := (T.data p).schedule
  by_cases empty : R.initial = []
  · have result := Oracle.Routing.Plan.names_empty_after_initial R.run empty i
    rw [result]
    simp
  by_cases missing : ∃ k : Fin R.steps,k.val < i.val ∧ R.options k = []
  · obtain ⟨k,before,hk⟩ := missing
    have result := R.names_empty_after_option k hk i before
    rw [result]
    simp
  · have nonempty (k : Fin R.steps) (before : k.val < i.val) : R.options k ≠ [] := by
      intro h
      exact missing ⟨k,before,h⟩
    by_cases early : i.val ≤ p.steps
    · let last : Fin (p.steps+1) := ⟨i.val,by omega⟩
      have all (k : Fin last.val) : (T.data p).schedule.options ⟨k.val,by simp [Visits.schedule]; omega⟩ ≠ [] := by
        apply nonempty
        exact k.isLt
      obtain ⟨C,P,m⟩ := short p proper permits last empty all
      exact T.openData_original_prefix_width p last P m H i (by simp [last])
    · have final : i = Fin.last (p.steps+1) := Fin.ext (show i.val = p.steps + 1 by omega)
      have all (k : Fin R.steps) : R.options k ≠ [] := by
        apply nonempty
        rw [final]
        exact k.isLt
      obtain ⟨C,P,m⟩ := cycle p proper permits empty all
      exact T.cycleOpenData_original_prefix_width p H P m i

end Holant.Oracle.Transfer.Local
