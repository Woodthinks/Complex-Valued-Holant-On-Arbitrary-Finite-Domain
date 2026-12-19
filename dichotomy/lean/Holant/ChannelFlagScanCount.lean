import Holant.ChannelFlagScanGate

/-!
# Completion counts in a physical block
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

variable (p : D → D)

def counts (t : D) (a : X i) :=
  #{x : Word X | x i = a ∧ p (e x) = t}

theorem counts_bound (t : D) (a : X i) :
    counts e i p t a ≤ Fintype.card D :=
  (card_le_univ _).trans (Fintype.card_le_of_injective e e.injective)

theorem read_diagonal (t : D) :
    Axes.read e i (projector K p t) =
      diagonal (fun a => (counts e i p t a : K)) := by
  have hc : corner e (projector K p t) = projector K (p ∘ e) t := by
    ext x y
    rw [corner,mul_inc,inc_mul]
    simp [projector,Matrix.diagonal_apply,e.injective.eq_iff]
  have hs (A : Op K (Word X)) : trace (extend e A * projector K p t) =
      trace (A * projector K (p ∘ e) t) := by
    rw [← hc,corner,extend,Matrix.mul_assoc (inc K e * A),Matrix.mul_assoc (inc K e),Matrix.trace_mul_comm (inc K e)]
    simp only [Matrix.mul_assoc]
  ext a b
  change trace (extend e (axis i (Matrix.single b a 1)) * projector K p t) = _
  rw [hs,Matrix.trace,diagonal_apply]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl,counts,← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    rw [diag_apply,projector,mul_diagonal,axis_at i _ x x (fun _ _ => rfl)]
    by_cases h : x i = a
    · simp [h]
    simp [h,Ne.symm h]
  rw [ite_eq_right hab]
  refine sum_eq_zero fun x _ => ?_
  rw [diag_apply,projector,mul_diagonal,axis_at i _ x x (fun _ _ => rfl)]
  by_cases h : x i = a
  · simp [h,Ne.symm hab]
  simp [Ne.symm h]

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem total_stable (hg : InBlocks p G.g) (t : D) : Stable G (projector K p t) := by
  have hu : G.g.val * projector K p t = projector K p t * G.g.val := by
    ext x y
    rw [projector,mul_diagonal,diagonal_mul]
    by_cases hn : G.g.val x y = 0
    · simp [hn]
    rw [hg.1 _ _ hn,mul_comm]
  rw [stable,conj,hu,mul_assoc,G.g.val_inv,mul_one]
  intro x y h
  by_cases hn : x = y
  · rw [hn]
  exact (h (diagonal_apply_ne _ hn)).elim


end ReplayOp
end Holant.Channel.Filtration