import Framework.Simultaneous

/-! The common linear combinations respect arbitrary boundary changes and partial gluings. Bilinearity extends gluing of the original generators. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Observed.Model
open Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D L A B C : Type}
variable [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {M : Model r D} {N : Model r L}

theorem Together.permute {x : Table D A} {y : Table L A} (s : M.Together N x y) (e : A ≃ B) :
    M.Together N (fun t => x (t ∘ e)) (fun t => y (t ∘ e)) := by
  induction s with
  | atom G =>
    exact (show M.read (Glue.rename G e)=(fun t => M.read G (t ∘ e)) from funext (M.read_rename G e)) ▸
      (show N.read (Glue.rename G e)=(fun t => N.read G (t ∘ e)) from funext (N.read_rename G e)) ▸
        Together.atom (Glue.rename G e)
  | zero => exact Together.zero
  | add _ _ h k => exact Together.add h k
  | smul c _ h => exact Together.smul c h

variable [Fintype A] [DecidableEq A]

theorem Together.one_side (G : Pattern r (A ⊕ B))
    {a : Table D (A ⊕ C)} {b : Table L (A ⊕ C)} (u : M.Together N a b) :
    M.Together N (pair (M.read G) a) (pair (N.read G) b) := by
  induction u with
  | atom H =>
    rw [← read_join,← read_join]
    exact Together.atom _
  | zero =>
    convert (Together.zero (M := M) (N := N) (A := B ⊕ C)) using 1 <;> ext <;> simp [pair]
  | add _ _ h k =>
    convert Together.add h k using 1 <;> ext <;> simp [pair,mul_add,Finset.sum_add_distrib]
  | smul c _ h =>
    convert Together.smul c h using 1 <;> ext <;> simp [pair,Finset.mul_sum,mul_left_comm]

theorem Together.join {x : Table D (A ⊕ B)} {y : Table L (A ⊕ B)}
    {a : Table D (A ⊕ C)} {b : Table L (A ⊕ C)} (s : M.Together N x y) (u : M.Together N a b) :
    M.Together N (pair x a) (pair y b) := by
  induction s with
  | atom G => exact u.one_side G
  | zero =>
    convert (Together.zero (M := M) (N := N) (A := B ⊕ C)) using 1 <;> ext <;> simp [pair]
  | add _ _ h k =>
    convert Together.add h k using 1 <;> ext <;> simp [pair,add_mul,Finset.sum_add_distrib]
  | smul c _ h =>
    convert Together.smul c h using 1 <;> ext <;> simp [pair,Finset.mul_sum,mul_assoc]

end Holant.Framework.Observed.Model
