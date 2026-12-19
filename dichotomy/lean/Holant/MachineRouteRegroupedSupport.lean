import Holant.MachineTransitionDetect
import Holant.MachineRouteRegroupedTest

/-! A candidate uses the same visited prefix keys when its terminal
test reads the regrouped transfer. The guide support argument then
uses the native trace on the actual closed prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Transfer

open Tour Routing ClassicalSum.Cycle

variable {X I K : Type} {n b d : ℕ} [Field K] [DecidableEq K]

theorem Visits.accepts_selected (V : Visits X b d K n) (x : X) (a : V.schedule.available x)
    (wins : Key b d K → Bool) (l : Fin (n+1) → Fin b) (Y : Box d K) (T : Fin (n+1) → Box d K)
    (e : V.enter x = some (l 0,l 0,Y))
    (u : ∀ i, V.action i x = some (l i,l (finRotate _ i),T i)) :
    (V.schedule.withTerminal wins).accepts x ↔ wins (l 0,l 0,Y * (List.ofFn T).prod) = true := by
  let z := prefixKey (wrap l) Y T
  have t : V.schedule.enter x = some (z 0) := by
    unfold z
    rw [prefix_enter]
    exact e
  have g (i : Fin (n+1)) : (V.schedule.action i x).bind (attach (z i.castSucc)) = some (z i.succ) := by
    change (V.action i x).bind (attach (z i.castSucc)) = _
    rw [u,Option.bind_some]
    have q := prefix_step (wrap l) Y T i
    rw [wrap_cast,show wrap l i.succ = l (finRotate _ i) from Fin.cons_succ _ _ _] at q
    exact q
  have r : wrap l 0 = l 0 := rfl
  have h := Schedule.computes_with_terminal V.schedule wins a z t g
  change (V.schedule.withTerminal wins).accepts x ↔ wins (z (Fin.last (n+1))) = true at h
  simpa only [z,prefixKey,r,wrap_last,segment_last] using h

def Local.batchRegrouped (D : Local X I n b d K) (G : Guide n b) (π : Equiv.Perm (Fin d × Fin d)) :
    Batch X := G.tests (fun p => (D.data p).schedule.withTerminal (terminalRegrouped π))

namespace Actual

variable {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
  {M : End n → Matrix (Fin d) (Fin d) K}
  (A : Actual D G x P M) (π : Equiv.Perm (Fin d × Fin d))

def returnMap (p : Tour.Path n) : Box d K :=
  Transition.Y (A.sector (p.position 0)) *
    (List.ofFn fun i => A.transfer (p.position i) (p.position (finRotate _ i))).prod

def NativeTrace : Prop := ∀ p : Tour.Path n, p.Proper → G.Permits p →
  (partialTrace ((A.returnMap p).submatrix π π) ≠ 0 ↔
    ((∀ i, A.pureAt p i) → (List.ofFn (A.coefficients p)).prod.trace ≠ 0))

theorem regrouped_trace {p : Tour.Path n} (q : p.Proper) (f : G.Permits p) (h : A.NativeTrace π) :
    ((D.data p).schedule.withTerminal (terminalRegrouped π)).accepts x ↔
      ((∀ i, A.pureAt p i) → (List.ofFn (A.coefficients p)).prod.trace ≠ 0) := by
  have he := (D.data p).accepts_selected x (D.available p A.seen) (terminalRegrouped π)
    (A.label ∘ p.position) (Transition.Y (A.sector (p.position 0)))
    (fun i => A.transfer (p.position i) (p.position (finRotate _ i)))
    (A.initial _) (fun i => A.option _ _ (f i))
  exact he.trans (by simpa only [terminalRegrouped,decide_eq_true_eq,true_and,returnMap] using h p q f)

theorem correct_regrouped {p : Tour.Path n} (q : p.Proper) (f : G.Permits p) (h : A.NativeTrace π) :
    ((D.data p).schedule.withTerminal (terminalRegrouped π)).accepts x ↔
      (p.Follows P → Guide.trace M p ≠ 0) :=
  (A.regrouped_trace π q f h).trans ((A.local_trace f).symm.trans (A.correct q f))

theorem support_regrouped (h : A.NativeTrace π) :
    (∀ z ∈ P.walks M, z.value ≠ 0) ↔ ∀ i, ((D.batchRegrouped G π).trial i).accepts x := by
  refine G.all_pass P M A.representative A.predictable
    (fun p => (D.data p).schedule.withTerminal (terminalRegrouped π)) x ?_
    (fun _ q f => A.correct_regrouped π q f h)
  intro j
  by_cases a : A.activeAt ((P.track j).position 0)
  · exact Or.inl (A.eligible a (P.track_follows j))
  · exact Or.inr (A.inactive_trace a (P.track_proper j) (P.track_follows j))

end Actual

namespace Site

variable {w : ℕ} {U : Sorted (Routing.Alphabet w)} (D : Site U n b d K)
  (V : Sorted (Routing.Alphabet w)) (G : Guide n b) (π : Equiv.Perm (Fin d × Fin d))

def panelRegrouped (h : D.Limited G w) : Panel w where
  inputs := U
  lines := V
  batch := D.batchRegrouped G π
  narrow := D.width G h
  scope := D.places G

theorem local_of_regrouped_reads (r : Reads D) (h : D.Limited G w) : (D.panelRegrouped V G π h).Local := by
  rintro ⟨j,_|i|_⟩ z x y a
  · have e := (r ((G.routeAt j).position 0) x y a).1
    exact congrArg (fun k => decide (k = some (((D.data (G.routeAt j)).schedule.run).key 0 (z j 0)))) e
  · let p := G.routeAt j
    have e := (r (p.position i) x y a).2 (p.position (finRotate _ i))
    let Q := (D.data p).schedule.run
    let u := Q.key i.castSucc (z j i.castSucc)
    let v := Q.key i.succ (z j i.succ)
    exact congrArg (fun k : Option (Key b d K) => decide (k.bind (attach u) = some v)) e
  · rfl

end Site
end Holant.Oracle.Transfer
