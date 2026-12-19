import Holant.MachineTransitionLocal

/-!
# A fixed physical assignment

Inactive edges are represented by one-step loops of nonzero weight.
Following the active partner carries an active block to the next
position. A wholly registered route has its own trace test in the
registered contraction and is used only on that support.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Tour ClassicalSum.Cycle

variable {X I K : Type} {n b d : ℕ} [Field K]

structure Actual (D : Local X I n b d K) (G : Guide n b) (x : X)
    (P : Pairing n) (M : End n → Matrix (Fin d) (Fin d) K) where
  rule : Guide.Rule n b
  active : Station n b → Prop
  label : End n → Fin b
  sector : End n → Matrix (Fin d) (Fin d) K
  entry : End n → End n → Matrix (Fin d) (Fin d) K
  transfer : End n → End n → Box d K
  pure : End n → End n → Prop
  representative : G.Representative rule
  predictable : Guide.Predictable rule active
  seen : D.supported x
  initial : ∀ s, D.enter s x = some (label s,label s,Transition.Y (sector s))
  option : ∀ s t, (∃ u v, G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
    D.action s t x = some (label s,label t,transfer s t)
  step : ∀ s t, (∃ u v, G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
    Transition.Step (sector s) (sector t) (entry s t) (transfer s t) (pure s t)
  successor : ∀ s, active (s,label s) →
    active (P.advance s,label (P.advance s)) ∧ rule (s,label s) (P.advance s,label (P.advance s))
  matchStep : ∀ s t, active (s,label s) → (pure s t ↔ P.advance s = t)
  coefficient : ∀ s, active (s,label s) → entry s (P.advance s) = M s
  inactive : ∀ s, ¬active (s,label s) → P.advance s = s ∧ (M s).trace ≠ 0
  registered : ∀ p : Tour.Path n, p.Proper → G.Permits p →
    ¬active (p.position 0,label (p.position 0)) →
    (∀ i, pure (p.position i) (p.position (finRotate _ i))) →
    (List.ofFn fun i => entry (p.position i) (p.position (finRotate _ i))).prod.trace ≠ 0

namespace Actual
variable {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
variable {M : End n → Matrix (Fin d) (Fin d) K}
variable (A : Actual D G x P M)

def activeAt (s : End n) := A.active (s,A.label s)
def pureAt (p : Tour.Path n) (i : Fin (p.steps+1)) :=
  A.pure (p.position i) (p.position (finRotate _ i))
def coefficients (p : Tour.Path n) (i : Fin (p.steps+1)) :=
  A.entry (p.position i) (p.position (finRotate _ i))

variable {p : Tour.Path n}

theorem follows (a : A.activeAt (p.position 0)) (g : ∀ i, A.pureAt p i) :
    p.Follows P := by
  have t (i : Fin (p.steps+1)) : A.activeAt (p.position i) := by
    induction i using Fin.induction with
    | zero => exact a
    | succ i ih =>
      have h := A.matchStep _ _ ih |>.mp (g i.castSucc)
      have e : P.advance (p.position i.castSucc) = p.position i.succ :=
        h.trans (congrArg p.position (finRotate_of_lt i.isLt))
      exact e ▸ (A.successor _ ih).1
  exact fun i => (A.matchStep _ _ (t i)).mp (g i)

theorem stays (a : A.activeAt (p.position 0)) (g : p.Follows P)
    (i : Fin (p.steps+1)) : A.activeAt (p.position i) := by
  induction i using Fin.induction with
  | zero => exact a
  | succ i ih =>
    have e : P.advance (p.position i.castSucc) = p.position i.succ :=
      (g i.castSucc).trans (congrArg p.position (finRotate_of_lt i.isLt))
    exact e ▸ (A.successor _ ih).1

theorem registered_test (a : A.activeAt (p.position 0)) (g : p.Follows P) :
    (∀ i, A.pureAt p i) ∧ A.coefficients p = M ∘ p.position := by
  constructor
  · exact fun i => (A.matchStep _ _ (A.stays a g i)).mpr (g i)
  · funext i
    unfold coefficients
    rw [← g i]
    exact A.coefficient _ (A.stays a g i)

theorem eligible (a : A.activeAt (p.position 0)) (g : p.Follows P) :
    Guide.Supported A.rule A.active p := by
  refine ⟨fun i => (p.position i,A.label (p.position i)),a,fun _ => rfl,?_⟩
  intro i
  dsimp only
  rw [← g i]
  exact (A.successor _ (A.stays a g i)).2

include A in
theorem inactive_trace (a : ¬ A.activeAt (p.position 0)) (h : p.Proper) (g : p.Follows P) :
    Guide.trace M p ≠ 0 := by
  obtain ⟨r,u⟩ := A.inactive _ a
  obtain ⟨n,f⟩ := p
  cases n with
  | zero => simpa [Guide.trace] using u
  | succ n =>
    have t : f (0 : Fin (n+2)) = f (Fin.succ 0) :=
      (r.symm.trans (g 0)).trans (congrArg f (finRotate_of_lt (Nat.succ_pos n)))
    exact False.elim ((h.2 (Fin.succ 0) (by simp)).ne (congrArg Prod.fst t))

end Actual
end Holant.Oracle.Transfer
