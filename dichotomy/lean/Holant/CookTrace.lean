import Holant.ChannelGraph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Trace

/-!
# Projectors on a directed cycle

Consecutive unequal sectors annihilate the entire contraction. A constant
sector contributes its rank, including on cycles of length one.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Sector
open Channel Channel.Mixing
open scoped Classical

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]
variable {P : I → Op D} {W : Matrix I I ℝ}

structure Family (P : I → Op D) (W : Matrix I I ℝ) : Prop where
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  nonzero : ∀ i, P i ≠ 0
  total : ∑ i, P i = 1
  strict : StrictClassical W

theorem of_diagonal (h : DiagonalGraph P W) : Family P W :=
  ⟨h.idem,h.orth,h.nonzero,h.total,h.strict⟩

def size (M : Op D) := Module.finrank ℂ (LinearMap.range M.toLin')

theorem trace_size (M : Op D) (h : M * M = M) : M.trace = (size M : ℂ) := by
  have e : IsIdempotentElem M.toLin' := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.toLin'_mul,h]
  exact (Matrix.trace_toLin'_eq M).symm.trans
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr e).trace

theorem size_pos (M : Op D) (h : M * M = M) (nz : M ≠ 0) :
    0 < size M := by
  have e : IsIdempotentElem M.toLin' := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.toLin'_mul,h]
  apply Nat.pos_of_ne_zero
  intro hz
  have q := (LinearMap.IsIdempotentElem.trace_eq_zero_iff e).mp (by
    rw [Matrix.trace_toLin'_eq,trace_size M h,hz,Nat.cast_zero])
  exact nz (Matrix.toLin'.injective (q.trans (map_zero _).symm))

def chain {n : ℕ} (A : Fin (n+1) → Op D) (a b : D) :=
  ∑ x : Fin n → D, ∏ i : Fin (n+1), A i
    (Fin.cons (α := fun _ => D) a x i) (Fin.snoc (α := fun _ => D) x b i)

omit [DecidableEq D] in
theorem chain_step {n : ℕ} (A : Fin (n+2) → Op D) (a b : D) :
    chain A a b = ∑ z, A 0 a z * chain (fun j => A j.succ) z b := by
  unfold chain
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show (Fin.consEquiv (fun _ : Fin (n+1) => D)) (z,x) =
    Fin.cons (α := fun _ => D) z x from rfl]
  simp only [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ]

theorem collapse (h : Family P W) {n : ℕ} (p : Fin (n+1) → I) (a b : D) :
    chain (fun i => P (p i)) a b =
      if ∀ i, p i = p 0 then P (p 0) a b else 0 := by
  induction n generalizing a with
  | zero => simp [chain,Fin.snoc_zero]
  | succ n ih =>
    rw [chain_step]
    let q : Fin (n+1) → I := fun i => p i.succ
    have e : (∀ i, p i = p 0) ↔ p 0 = q 0 ∧ ∀ i, q i = q 0 := by
      constructor
      · intro f
        exact ⟨(f _).symm,fun i => (f _).trans (f _).symm⟩
      · rintro ⟨r,s⟩
        exact Fin.cases rfl (fun i => (s i).trans r.symm)
    simp only [e]
    change (∑ z, P (p 0) a z * chain (fun i => P (q i)) z b) = _
    simp only [ih q]
    by_cases s : ∀ i, q i = q 0
    · simp only [s,implies_true,ite_true,and_true,← Matrix.mul_apply]
      by_cases r : p 0 = q 0
      · rw [ite_eq_left r,r,h.idem]
      · rw [ite_eq_right r,h.orth _ _ r,Matrix.zero_apply]
    · simp [s]

omit [DecidableEq D] in
theorem rotate {n : ℕ} (A : Fin (n+1) → Op D) :
    (∑ x : Fin (n+1) → D, ∏ i, A i (x i) (x (finRotate _ i))) =
      ∑ a, chain A a a := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp, Fintype.sum_prod_type]
  simp only [chain,Fin.consEquiv_apply,Fin.snoc_eq_cons_rotate]

theorem cycle (h : Family P W) {n : ℕ} (p : Fin n → I) (z : Fin n) :
    (∑ x : Fin n → D, ∏ i, P (p i) (x i) (x (finRotate n i))) =
      if ∀ i, p i = p z then (size (P (p z)) : ℂ) else 0 := by
  cases n with
  | zero => exact z.elim0
  | succ n =>
    rw [rotate (fun i => P (p i))]
    simp only [collapse h]
    by_cases e : ∀ i, p i = p 0
    · rw [ite_eq_left (fun i => (e i).trans (e z).symm), e z]
      simp only [ite_eq_left e]
      exact trace_size _ (h.idem _)
    · have f : ¬ ∀ i, p i = p z := fun f => e (fun i => (f i).trans (f 0).symm)
      simp [e,f]

end Holant.Cook.Sector
