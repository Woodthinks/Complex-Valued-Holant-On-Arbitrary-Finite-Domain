import Holant.MachinePairedValue

/-!
# Different spin dimensions on the pure wires

Extend each local pair by zero to a common dimension. An assignment
that uses any extra spin vanishes at an incident pair. This also
covers a loop, repeated dimensions and the empty network.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour.Pairing
open ClassicalSum.Cycle

variable {n : ℕ} {K : Type} [Field K] (P : Pairing n) (w : Fin n → ℕ)
variable (A : End n → ℕ → ℕ → K) (q : End n → Prop) [DecidablePred q]

def small := ∑ x : ∀ i, Fin (w i),
  ∏ s : {s // q s}, A s.val (x s.val.1).val (x (P.join s.val).1).val

def pad (d : ℕ) (s : End n) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun a b => if a.val < w s.1 ∧ b.val < w (P.join s).1 then A s a.val b.val else 0

theorem pad_transpose (h : ∀ s a b, A (P.join s) a b = A s b a) (d : ℕ) (s : End n) :
    P.pad w A d (P.join s) = (P.pad w A d s).transpose := by
  ext a b
  simp only [pad,Matrix.of_apply,Matrix.transpose_apply,h s,P.twice,and_comm]

variable (hq : ∀ s, q (P.join s) ↔ ¬q s)
include hq

theorem padded {d : ℕ} (hw : ∀ i, w i ≤ d) :
    P.small w A q = P.network (P.pad w A d) q := by
  let extend : (∀ i, Fin (w i)) → Fin n → Fin d :=
    fun x i => ⟨(x i).val,Nat.lt_of_lt_of_le (x i).isLt (hw i)⟩
  unfold small network
  refine Fintype.sum_of_injective extend ?_ _ _ ?_ ?_
  · intro x y e
    exact funext fun i => Fin.ext (congrArg (fun v : Fin d => v.val) (congrFun e i))
  · intro x h
    have t : ∃ i, ¬(x i).val < w i := by
      by_contra! a
      exact h ⟨fun i => ⟨_,a i⟩,rfl⟩
    obtain ⟨i,hi⟩ := t
    let s := (i,false)
    by_cases e : q s
    · apply Finset.prod_eq_zero (Finset.mem_univ (⟨s,e⟩ : {j // q j}))
      exact ite_eq_right (fun h => hi h.1)
    · apply Finset.prod_eq_zero (Finset.mem_univ (⟨P.join s,(hq _).mpr e⟩ : {j // q j}))
      apply ite_eq_right
      intro a
      have t : (x (P.join (P.join s)).1).val < w (P.join (P.join s)).1 := a.2
      rw [P.twice] at t
      exact hi t
  · intro x
    apply Finset.prod_congr rfl
    intro s _
    exact (ite_eq_left (And.intro (x s.val.1).isLt (x (P.join s.val).1).isLt)).symm

theorem small_eval {d : ℕ} (hw : ∀ i, w i ≤ d) (h : ∀ s a b, A (P.join s) a b = A s b a) :
    P.small w A q = Walk.product (P.walks (P.pad w A d)) :=
  (P.padded w A q hq hw).trans (P.trace_formula _ q (P.pad_transpose w A h d) hq)

end Holant.Oracle.Tour.Pairing
