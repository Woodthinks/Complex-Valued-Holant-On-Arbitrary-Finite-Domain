import Holant.MachineUntil

/-!
# A bounded loop with a terminal return

A successful transition updates the register. A terminal result exits.
Only registers reachable after k updates enter the space bound.
-/

set_option autoImplicit false
namespace Holant.Oracle.Iter
variable {A B : Type}

def run (step : A → Except B A) (u : A) : ℕ → Except B A
  | 0 => .ok u
  | k+1 => (run step u k).bind step

def result (d : B) : Except B A → B
  | .error t => t
  | .ok _ => d

theorem succ (step : A → Except B A) (u : A) (k : ℕ) :
    run step u (k+1) = (step u).bind (fun v => run step v k) := by
  induction k with
  | zero => rw [run,run]; change step u = _; cases step u <;> rfl
  | succ k ih => rw [run,ih]; cases step u <;> rfl

theorem invariant {step : A → Except B A} {u : A} (P : ℕ → A → Prop) (h : P 0 u)
    (hs : ∀ k v w, P k v → step v = .ok w → P (k+1) w)
    {k : ℕ} {v : A} (he : run step u k = .ok v) : P k v := by
  induction k generalizing v with
  | zero => cases he; exact h
  | succ k ih =>
    rw [run] at he
    cases hx : run step u k with
    | error _ => simp [hx,Except.bind] at he
    | ok w => rw [hx] at he; exact hs k w v (ih hx) he

end Holant.Oracle.Iter

namespace Holant.Oracle.Tape
variable {X : Type} {enc : X → Word} {A B : X → Type}
variable {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {m n : X → ℕ}
variable {u : ∀ x, A x} {d : ∀ x, B x}

theorem loop (step : ∀ x, A x → Except (B x) (A x)) (hn : Counts enc n)
    (hu : Tape enc a u) (hd : Tape enc b d)
    (hs : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) v →
      Tape code (fun y => err (b (r y)) (a (r y))) (fun y => step (r y) (v y)))
    (poly : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x k, k ≤ n x → ∀ v, Iter.run (step x) (u x) k = .ok v →
      (a x v).length ≤ m x) :
    Tape enc b (fun x => Iter.result (d x) (Iter.run (step x) (u x) (n x))) := by
  have t : Tape enc (fun x => err (b x) (a x)) (fun x => Iter.run (step x) (u x) (n x)) := by
    refine scanExcept _ hn (hu.ok _) ?_ ?_ poly size
    · intro x k _ y he
      rw [Iter.run,he]
      rfl
    · intro Y code r k v _ hr _ hv he
      exact (hs r v hr hv).cong (fun y => by rw [Iter.run,he]; rfl)
  apply t.splitExcept
  · intro Y code r v _ hv he
    exact hv.cong (fun y => by rw [he]; rfl)
  · intro Y code r v hr _ he
    exact (hd.read _ hr).cong (fun y => by rw [he]; rfl)

end Holant.Oracle.Tape
