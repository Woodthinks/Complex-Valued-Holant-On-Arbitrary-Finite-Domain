import Holant.MachineRouteNativeActualData
import Holant.MachineRouteTerminalModel
import Holant.ClassicalRouteSpinComparison
import Holant.MachineRouteCarrierTrace
import Holant.MachineRouteSpinFrames
import Holant.MachineTransitionWidth

/-! The actual selected return is one of the numerical prefix keys.
Its regrouped trace is verified in the native spin model, with each
coefficient read transported in the reciprocal spin frames. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Transfer.NativeActual

open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Pauli.Route
open scoped Classical

variable {X I Ω K L : Type} {n b d r : ℕ} [Fintype Ω] [Field K] [Field L]
  {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
  {M : End n → Matrix (Fin r) (Fin r) K}
  (A : NativeActual D G x P M)

def returnKey (p : Tour.Path n) : Key b d K :=
  (A.label (p.position 0),A.label (p.position 0),A.returnMap p)

theorem return_key_named [DecidableEq K] (p : Tour.Path n) (f : G.Permits p) :
    ∃ k : (D.data p).schedule.Label (Fin.last _), (D.data p).schedule.key (Fin.last _) k = A.returnKey p := by
  let win := fun k : Key b d K => decide (k = A.returnKey p)
  have run := (D.data p).accepts_selected x (D.available p A.seen) win
    (A.label ∘ p.position) (Transition.Y (A.sector (p.position 0))) (A.transfers p)
    (A.initial _) (fun i => A.option _ _ (f i))
  have accepted : ((D.data p).schedule.withTerminal win).accepts x := run.mpr (by simp [win,returnKey,returnMap])
  obtain ⟨keys,_,_,last⟩ := accepted
  exact ⟨keys (Fin.last _),of_decide_eq_true last⟩

private theorem trace_partialTrace {S : Type} [Fintype S] (T : MapOn S K) :
    (partialTrace T).trace = T.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,partialTrace,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem reset_test (π : Equiv.Perm (Fin d × Fin d)) {p : Tour.Path n}
    (f : G.Permits p) (reset : ¬∀ i, A.pureAt p i) :
    partialTrace ((A.returnMap p).submatrix π π) ≠ 0 := by
  obtain ⟨M,h⟩ := A.return_step f
  intro zero
  have trace := trace_partialTrace ((A.returnMap p).submatrix π π)
  have reindex : ((A.returnMap p).submatrix π π).trace = (A.returnMap p).trace :=
    Equiv.sum_comp π (fun i => A.returnMap p i i)
  rw [zero,Matrix.trace_zero,reindex,h.product reset,Pauli.Route.trace_Z h.start] at trace
  exact zero_ne_one trace

variable (e : Fin d ≃ Ω × Ω) (j : K →+* L)

abbrev unnumberedReturn (p : Tour.Path n) := unnumberTransfer e (A.returnMap p)

theorem return_test_overfield (p : Tour.Path n) :
    partialTrace (regroupMap ((A.unnumberedReturn e p).map j)) ≠ 0 ↔
      partialTrace ((A.returnMap p).submatrix (numberedRegroup e) (numberedRegroup e)) ≠ 0 := by
  let T := A.unnumberedReturn e p
  have natural : partialTrace (regroupMap (T.map j)) = (partialTrace (regroupMap T)).map j := by
    ext a b
    simp only [partialTrace,regroupMap,Matrix.map_apply,Matrix.submatrix_apply,Matrix.of_apply,map_sum]
  change partialTrace (regroupMap (T.map j)) ≠ 0 ↔ _
  rw [natural]
  refine (not_congr ?_).trans (partialTrace_numbered_regroup e _).symm
  constructor
  · intro h
    exact Matrix.ext fun a b => j.injective (by
      simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using congrFun (congrFun h a) b)
  · intro h
    rw [h,Matrix.map_zero _ (map_zero _)]

structure ReturnRead (p : Tour.Path n) where
  model : ClosedNativeReturn ((A.unnumberedReturn e p).map j)
  branch : model.pureReturn ↔ ∀ i, A.pureAt p i
  coefficient : (∀ i, A.pureAt p i) → (letI := model.spinFinite
    model.M.trace ≠ 0 ↔ (List.ofFn (A.coefficients p)).prod.trace ≠ 0)

structure PureReturnRead (p : Tour.Path n) where
  model : ClosedNativeReturn ((A.unnumberedReturn e p).map j)
  pure : model.pureReturn
  coefficient : letI := model.spinFinite
    model.M.trace ≠ 0 ↔ (List.ofFn (A.coefficients p)).prod.trace ≠ 0

theorem nativeTrace_of_pureReturns
    (h : ∀ p : Tour.Path n, p.Proper → G.Permits p → (∀ i, A.pureAt p i) → A.PureReturnRead e j p) :
    A.NativeTrace (numberedRegroup e) := by
  intro p q f
  by_cases pure : ∀ i, A.pureAt p i
  · let t := h p q f pure
    refine (A.return_test_overfield e j p).symm.trans (t.model.test.trans ?_)
    exact (Iff.intro (fun a => a t.pure) (fun a _ => a)).trans
      (t.coefficient.trans (Iff.intro (fun a _ => a) (fun a => a pure)))
  · exact ⟨fun _ h => (pure h).elim,fun _ => A.reset_test (numberedRegroup e) f pure⟩

theorem nativeTrace_of_returns (h : ∀ p : Tour.Path n, p.Proper → G.Permits p → A.ReturnRead e j p) :
    A.NativeTrace (numberedRegroup e) := by
  intro p q f
  let read := h p q f
  refine (A.return_test_overfield e j p).symm.trans (read.model.test.trans ?_)
  constructor
  · intro t pure
    exact (read.coefficient pure).mp (t (read.branch.mpr pure))
  · intro t pure
    have h := read.branch.mp pure
    exact (read.coefficient h).mpr (t h)

theorem coefficient_trace_map (p : Tour.Path n) :
    (List.ofFn fun i => (A.coefficients p i).map j).prod.trace = j (List.ofFn (A.coefficients p)).prod.trace := by
  let walk : Walk K := ⟨r,p.steps,A.coefficients p⟩
  change (walk.change j).value = j walk.value
  rw [Walk.value_correct,Walk.change_contraction,← Walk.value_correct]

theorem coefficient_of_framed_product (p : Tour.Path n)
    (s : ClosedNativeReturn ((A.unnumberedReturn e p).map j)) :
    letI := s.spinFinite
    ∀ (B : Fin (p.steps+1) → Matrix s.Spin s.Spin L)
      (U : Fin (p.steps+1) → Matrix (Fin r) s.Spin L) (V : Fin (p.steps+1) → Matrix s.Spin (Fin r) L),
      (List.ofFn B).prod = s.M → (∀ i, V i * U i * B i = B i) →
      (∀ i, ∃ c : L, c ≠ 0 ∧ (A.coefficients p i).map j = c • (U i * B i * V (finRotate _ i))) →
        (s.M.trace ≠ 0 ↔ (List.ofFn (A.coefficients p)).prod.trace ≠ 0) := by
  let : Fintype s.Spin := s.spinFinite
  intro B U V prod support fit
  have trace := Oracle.Transfer.projective_framed_cycle_nonzero B U V
    (fun i => (A.coefficients p i).map j) support fit
  rw [A.coefficient_trace_map j,prod,map_ne_zero_iff j j.injective] at trace
  exact trace.symm

theorem coefficient_trace_of_projective (p : Tour.Path n)
    (B : Fin (p.steps+1) → Matrix (Fin r) (Fin r) L)
    (fit : ∀ i, ∃ c : L, c ≠ 0 ∧ (A.coefficients p i).map j = c • B i) :
    (List.ofFn (A.coefficients p)).prod.trace ≠ 0 ↔ (List.ofFn B).prod.trace ≠ 0 := by
  have trace := Oracle.Transfer.trace_of_projective_steps B (fun i => (A.coefficients p i).map j) fit
  rwa [A.coefficient_trace_map j,map_ne_zero_iff j j.injective] at trace

def PureReturnRead.of_framed_product (p : Tour.Path n)
    (s : ClosedNativeReturn ((A.unnumberedReturn e p).map j)) (pure : s.pureReturn) :
    letI := s.spinFinite
    ∀ (B : Fin (p.steps+1) → Matrix s.Spin s.Spin L)
      (U : Fin (p.steps+1) → Matrix (Fin r) s.Spin L) (V : Fin (p.steps+1) → Matrix s.Spin (Fin r) L),
      (List.ofFn B).prod = s.M → (∀ i, V i * U i * B i = B i) →
      (∀ i, ∃ c : L, c ≠ 0 ∧ (A.coefficients p i).map j = c • (U i * B i * V (finRotate _ i))) →
        A.PureReturnRead e j p := by
  let : Fintype s.Spin := s.spinFinite
  intro B U V prod support fit
  exact ⟨s,pure,A.coefficient_of_framed_product e j p s B U V prod support fit⟩

end Holant.Oracle.Transfer.NativeActual
