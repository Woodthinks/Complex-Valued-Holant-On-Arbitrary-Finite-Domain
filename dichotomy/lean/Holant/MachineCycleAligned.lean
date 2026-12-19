import Holant.MachineCycleHistory

/-!
# Local tests suffice for predictability

The two histories supplied to a comparison need agree on every formal
position visited so far. This follows by induction from the comparison
rule, without identifying any pair of endpoint block labels.
-/

set_option autoImplicit false
namespace Holant.Oracle.Tour.Guide
variable {n b : ℕ} (R : Rule n b) (active : Station n b → Prop)

inductive Aligned (s : Station n b) : ℕ → Station n b → Station n b → Prop where
  | here : Aligned s 0 s s
  | step {k x y u v} : Aligned s k x y → R x u → R y v → u.1 = v.1 → Aligned s (k+1) u v

def Compare :=
  ∀ s, active s → ∀ k x y, Aligned R s k x y →
    ∀ z, R x z → (∃ w, R y w) ∧ ∀ w, R y w → w.1 = z.1

variable {R active}

theorem Compare.aligned (c : Compare R active) {s x y : Station n b} {k : ℕ}
    (a : active s) (u : History R s k x) (v : History R s k y) : Aligned R s k x y := by
  induction k generalizing x y with
  | zero => cases u; cases v; exact .here
  | succ k ih =>
    cases u with
    | step hx hu =>
      cases v with
      | step hy hv =>
        have p := ih hx hy
        exact p.step hu hv ((c s a _ _ _ p _ hu).2 _ hv).symm

theorem Compare.predictable (c : Compare R active) : Predictable R active :=
  fun s a k x y u v => c s a k x y (c.aligned a u v)

theorem Aligned.left {s x y : Station n b} {k : ℕ} (t : Aligned R s k x y) :
    History R s k x := by
  induction t with
  | here => exact .here
  | step _ h _ _ ih => exact ih.step h

theorem Aligned.right {s x y : Station n b} {k : ℕ} (t : Aligned R s k x y) :
    History R s k y := by
  induction t with
  | here => exact .here
  | step _ _ h _ ih => exact ih.step h

theorem Aligned.same {s x y : Station n b} {k : ℕ} (t : Aligned R s k x y) :
    x.1 = y.1 := by
  cases t with
  | here => rfl
  | step _ _ _ e => exact e

end Holant.Oracle.Tour.Guide
