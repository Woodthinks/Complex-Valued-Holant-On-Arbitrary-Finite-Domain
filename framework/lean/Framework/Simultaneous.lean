import Framework.ObservationIso

/-! Keep the same coefficients on the same diagrams in the two models. Every linear combination in either model has a partner. A partner is unique after quotienting by the trace radical. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed.Model
open Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D L A : Type}
variable [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable (M : Model r D) (N : Model r L)

inductive Together : Table D A → Table L A → Prop where
  | atom (G : Pattern r A) : Together (M.read G) (N.read G)
  | zero : Together 0 0
  | add {a b x y} : Together a x → Together b y → Together (a+b) (x+y)
  | smul (c : ℂ) {a b} : Together a b → Together (c • a) (c • b)

theorem partner (x : on M.labels A) :
    ∃ y : on N.labels A, M.Together N x.val y.val := by
  obtain ⟨x,t⟩ := x
  induction t using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨G,rfl⟩ := h
    obtain ⟨H,rfl⟩ := M.mark.surjective G
    exact ⟨⟨_,N.read_mem H⟩,.atom H⟩
  | zero => exact ⟨0,.zero⟩
  | add _ _ _ _ s t =>
    obtain ⟨y,u⟩ := s
    obtain ⟨z,w⟩ := t
    exact ⟨y+z,.add u w⟩
  | smul c _ _ s =>
    obtain ⟨y,u⟩ := s
    exact ⟨c • y,.smul c u⟩

variable [Fintype A] [DecidableEq A]

theorem pairing (x : Table D A) (y : Table L A)
    (h : ∀ G : Pattern r A, test x (M.read G)=test y (N.read G))
    {z : Table D A} {w : Table L A} (k : M.Together N z w) :
    test x z=test y w := by
  induction k with
  | atom G => exact h G
  | zero => simp [test]
  | add _ _ a b =>
    simpa only [test,Pi.add_apply,mul_add,Finset.sum_add_distrib] using congrArg₂ (· + ·) a b
  | smul c _ a =>
    simpa only [test,Pi.smul_apply,smul_eq_mul,mul_left_comm (x _),mul_left_comm (y _),
      ← Finset.mul_sum] using congrArg (c * ·) a

theorem transported (h : M.Agrees N) (x : on M.labels A) (y : on N.labels A)
    (k : M.Together N x.val y.val) :
    M.exchange N h A (view M.labels x)=view N.labels y := by
  rw [opposite]
  intro G
  rw [swap,swap y.val]
  exact M.pairing N (M.read G) (N.read G) (fun H => congrFun (congrFun (M.common N h) G) H) k

end Holant.Framework.Observed.Model
