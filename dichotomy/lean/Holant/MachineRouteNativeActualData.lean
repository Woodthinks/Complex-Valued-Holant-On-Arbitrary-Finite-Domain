import Holant.MachineRouteRegroupedSupport
import Holant.MachineCycleEmbedding

/-! The numerical guide uses physical double transfer boxes for its
prefixes and native spin coefficients for its cycle traces. The two
matrices live in different coordinate spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Transfer

open Matrix Tour Routing ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {X I K : Type} [Field K] {n b d r : ℕ}

structure ActualVisits (D : Local X I n b d K) (G : Guide n b) (x : X) where
  label : End n → Fin b
  sector : End n → Matrix (Fin d) (Fin d) K
  transfer : End n → End n → Box d K
  pure : End n → End n → Prop
  seen : D.supported x
  initial : ∀ s, D.enter s x = some (label s,label s,Transition.Y (sector s))
  option : ∀ s t, (∃ u v, G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
    D.action s t x = some (label s,label t,transfer s t)
  step : ∀ s t, (∃ u v, G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
    ∃ M, Step (sector s) (sector t) M (transfer s t) (pure s t)

/-- The original guide already supplies the physical portion. The native
coefficients are separate data and are never inferred from this projection. -/
def Actual.physicalVisits {D : Local X I n b d K} {G : Guide n b} {x : X}
    {P : Pairing n} {M : End n → Matrix (Fin d) (Fin d) K} (A : Actual D G x P M) : ActualVisits D G x where
  label := A.label
  sector := A.sector
  transfer := A.transfer
  pure := A.pure
  seen := A.seen
  initial := A.initial
  option := A.option
  step s t f := ⟨A.entry s t,A.step s t f⟩

structure NativeActual (D : Local X I n b d K) (G : Guide n b) (x : X)
    (P : Pairing n) (M : End n → Matrix (Fin r) (Fin r) K) extends ActualVisits D G x where
  rule : Guide.Rule n b
  active : Station n b → Prop
  entry : End n → End n → Matrix (Fin r) (Fin r) K
  representative : G.Representative rule
  predictable : Guide.Predictable rule active
  successor : ∀ s, active (s,label s) →
    active (P.advance s,label (P.advance s)) ∧ rule (s,label s) (P.advance s,label (P.advance s))
  matchStep : ∀ s t, active (s,label s) → (pure s t ↔ P.advance s = t)
  coefficient : ∀ s, active (s,label s) → entry s (P.advance s) = M s
  inactive : ∀ s, ¬active (s,label s) → P.advance s = s ∧ (M s).trace ≠ 0
  registered : ∀ p : Tour.Path n, p.Proper → G.Permits p → ¬active (p.position 0,label (p.position 0)) →
    (∀ i, pure (p.position i) (p.position (finRotate _ i))) →
      (List.ofFn fun i => entry (p.position i) (p.position (finRotate _ i))).prod.trace ≠ 0

namespace NativeActual

variable {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
  {M : End n → Matrix (Fin r) (Fin r) K} (A : NativeActual D G x P M)

def activeAt (s : End n) := A.active (s,A.label s)
def pureAt (p : Tour.Path n) (i : Fin (p.steps+1)) :=
  A.pure (p.position i) (p.position (finRotate _ i))
def coefficients (p : Tour.Path n) (i : Fin (p.steps+1)) :=
  A.entry (p.position i) (p.position (finRotate _ i))
def transfers (p : Tour.Path n) (i : Fin (p.steps+1)) :=
  A.transfer (p.position i) (p.position (finRotate _ i))
def returnMap (p : Tour.Path n) : Box d K :=
  Transition.Y (A.sector (p.position 0)) * (List.ofFn (A.transfers p)).prod

def NativeTrace (π : Equiv.Perm (Fin d × Fin d)) : Prop :=
  ∀ p : Tour.Path n, p.Proper → G.Permits p →
    (partialTrace ((A.returnMap p).submatrix π π) ≠ 0 ↔
      ((∀ i, A.pureAt p i) → (List.ofFn (A.coefficients p)).prod.trace ≠ 0))

theorem return_step {p : Tour.Path n} (f : G.Permits p) :
    ∃ S, Step (A.sector (p.position 0)) (A.sector (p.position 0)) S (A.returnMap p) (∀ i, A.pureAt p i) := by
  let P₀ (i : Fin (p.steps+1)) := A.sector (p.position i)
  let R := Fin.cons (α := fun _ => Matrix (Fin d) (Fin d) K) (P₀ 0) (fun i => P₀ (finRotate _ i))
  have src (i : Fin (p.steps+1)) : R i.castSucc = P₀ i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change R i.castSucc.succ = _
      dsimp only [R]
      rw [Fin.cons_succ]
      exact congrArg P₀ (finRotate_of_lt i.isLt)
  have dst (i : Fin (p.steps+1)) : R i.succ = P₀ (finRotate _ i) := Fin.cons_succ _ _ _
  choose S hS using fun i => A.step _ _ (f i)
  have movement (i : Fin (p.steps+1)) : Step (R i.castSucc) (R i.succ) (S i) (A.transfers p i) (A.pureAt p i) := by
    rw [src,dst]
    exact hS i
  have h := chain R S (A.transfers p) (A.pureAt p) movement
  have last : R (Fin.last _) = P₀ 0 := by
    change R (Fin.last p.steps).succ = _
    rw [dst,finRotate_last]
  rw [last,show R 0 = P₀ 0 from rfl] at h
  refine ⟨(List.ofFn S).prod,?_⟩
  change Step (P₀ 0) (P₀ 0) (List.ofFn S).prod
    (Y (P₀ 0) * (List.ofFn (A.transfers p)).prod) (∀ i,A.pureAt p i)
  rw [h.anchor]
  exact h

variable {p : Tour.Path n}

theorem follows (a : A.activeAt (p.position 0)) (g : ∀ i, A.pureAt p i) : p.Follows P := by
  have t (i : Fin (p.steps+1)) : A.activeAt (p.position i) := by
    induction i using Fin.induction with
    | zero => exact a
    | succ i ih =>
      have h := (A.matchStep _ _ ih).mp (g i.castSucc)
      have e := h.trans (congrArg p.position (finRotate_of_lt i.isLt))
      exact e ▸ (A.successor _ ih).1
  exact fun i => (A.matchStep _ _ (t i)).mp (g i)

theorem stays (a : A.activeAt (p.position 0)) (g : p.Follows P) (i : Fin (p.steps+1)) :
    A.activeAt (p.position i) := by
  induction i using Fin.induction with
  | zero => exact a
  | succ i ih =>
    have e := (g i.castSucc).trans (congrArg p.position (finRotate_of_lt i.isLt))
    exact e ▸ (A.successor _ ih).1

theorem test_coefficients (a : A.activeAt (p.position 0)) (g : p.Follows P) :
    (∀ i, A.pureAt p i) ∧ A.coefficients p = M ∘ p.position := by
  constructor
  · exact fun i => (A.matchStep _ _ (A.stays a g i)).mpr (g i)
  · funext i
    unfold coefficients
    rw [← g i]
    exact A.coefficient _ (A.stays a g i)

theorem eligible (a : A.activeAt (p.position 0)) (g : p.Follows P) : Guide.Supported A.rule A.active p := by
  refine ⟨fun i => (p.position i,A.label (p.position i)),a,fun _ => rfl,?_⟩
  intro i
  dsimp only
  rw [← g i]
  exact (A.successor _ (A.stays a g i)).2

theorem inactive_trace (a : ¬A.activeAt (p.position 0)) (q : p.Proper) (g : p.Follows P) :
    Guide.trace M p ≠ 0 := by
  obtain ⟨fixed,trace⟩ := A.inactive _ a
  rwa [Path.trace_of_zero_steps M (Path.steps_of_fixed g q fixed)]

variable [DecidableEq K]

theorem local_trace (π : Equiv.Perm (Fin d × Fin d)) (h : A.NativeTrace π)
    (q : p.Proper) (f : G.Permits p) :
    ((D.data p).schedule.withTerminal (terminalRegrouped π)).accepts x ↔
      ((∀ i, A.pureAt p i) → (List.ofFn (A.coefficients p)).prod.trace ≠ 0) := by
  have read := (D.data p).accepts_selected x (D.available p A.seen) (terminalRegrouped π)
    (A.label ∘ p.position) (Transition.Y (A.sector (p.position 0))) (A.transfers p)
    (A.initial _) (fun i => A.option _ _ (f i))
  exact read.trans (by simpa only [terminalRegrouped,decide_eq_true_eq,true_and,returnMap] using h p q f)

theorem correct (π : Equiv.Perm (Fin d × Fin d)) (h : A.NativeTrace π)
    (q : p.Proper) (f : G.Permits p) :
    ((D.data p).schedule.withTerminal (terminalRegrouped π)).accepts x ↔ (p.Follows P → Guide.trace M p ≠ 0) := by
  refine (A.local_trace π h q f).trans ?_
  by_cases a : A.activeAt (p.position 0)
  · constructor
    · intro h g
      obtain ⟨pure,coeff⟩ := A.test_coefficients a g
      have r := h pure
      rw [coeff] at r
      exact r
    · intro h g
      have follow := A.follows a g
      rw [(A.test_coefficients a follow).2]
      exact h follow
  · exact iff_of_true (A.registered p q f a) (A.inactive_trace a q)

theorem support (π : Equiv.Perm (Fin d × Fin d)) (h : A.NativeTrace π) :
    (∀ z ∈ P.walks M, z.value ≠ 0) ↔ ∀ i, ((D.batchRegrouped G π).trial i).accepts x := by
  refine G.all_pass P M A.representative A.predictable
    (fun p => (D.data p).schedule.withTerminal (terminalRegrouped π)) x ?_ (fun _ q f => A.correct π h q f)
  intro j
  by_cases a : A.activeAt ((P.track j).position 0)
  · exact Or.inl (A.eligible a (P.track_follows j))
  · exact Or.inr (A.inactive_trace a (P.track_proper j) (P.track_follows j))

end NativeActual
end Holant.Oracle.Transfer
