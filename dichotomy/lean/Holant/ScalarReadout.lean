import Holant.ClassicalJoin
import Holant.ClassicalPowers

/-! An ordinary closed network produces a pair of conjugate scalar tables.
The copy gate reads both factors at once. A positive trace moment then
disposes of the second factor, retaining the phase of the first. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed Conditional
open scoped MatrixOrder ComplexOrder Kronecker
variable {A I : Type} [Fintype I] [Fintype A] [DecidableEq A] {E : I → Op A}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D A}

theorem Code.read_trace (h : Code S P E) (H : Physical S) {M : Op A}
    (hm : P.Allows S M) : P.Allows S (diag E fun i => trace (E i * M)) := by
  have ho : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have hw := (h.copy.mul (ho.pair hm)).left
  rw [Register.control, Matrix.sum_mul, left_sum] at hw
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, left_tensor] at hw
  exact hw

def coeff (E : I → Op A) (M : Op A) (i : I) := trace (E i * M)

theorem Code.read_pair (h : Code S P E) (H : Physical S) {M : Op A}
    (hm : (P.pair P).Allows S (M ⊗ₖ Mᴴ)) :
    (P.pair P).Allows S (diag E (coeff E M) ⊗ₖ (diag E (coeff E M))ᴴ) := by
  have hw := (h.pair h).read_trace H hm
  have ht (i : I) : trace (E i * Mᴴ) = star (coeff E M i) := by
    rw [coeff, ← trace_conjTranspose, conjTranspose_mul, h.sectors.adj, trace_mul_comm]
  rw [diag_adj h.sectors]
  refine Eq.mp (congrArg ((P.pair P).Allows S) ?_) hw
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [diag, Fintype.sum_prod_type, prod, ← Matrix.mul_kronecker_mul,
    trace_kronecker, ht, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold coeff; ring

theorem diag_pos_pow (h : Sectors E) (f : I → ℂ) (n : ℕ) (hn : 0 < n) :
    diag E f ^ n = diag E (fun i => f i ^ n) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ, ih, diag_mul h]
    simp only [pow_succ]

theorem diag_moment (h : Sectors E) (f : I → ℂ) (hf : ∃ i, f i ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card I ∧ trace (diag E f ^ n) ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨i,hi⟩ := hf
  have ht := ClassicalSum.moment_fibers f (fun j => trace (E j)) (by
    intro n h1 h2
    have q := hz n h1 h2
    rw [diag_pos_pow h _ _ h1, diag, trace_sum] at q
    simpa only [trace_smul,smul_eq_mul,mul_comm] using q) (Set.rangeFactorization f i) hi
  have : Nonempty {x // Set.rangeFactorization f x = Set.rangeFactorization f i} := ⟨⟨i,rfl⟩⟩
  exact (Finset.sum_pos (fun j _ => h.strict j.val) Finset.univ_nonempty).ne' ht

theorem Code.phase_power (h : Code S P E) (H : Physical S) {M : Op A}
    (hm : (P.pair P).Allows S (M ⊗ₖ Mᴴ)) (hf : ∃ i, coeff E M i ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card I ∧
      P.Allows S (diag E (fun i => coeff E M i ^ n)) := by
  let Z := diag E (coeff E M)
  have hz : (P.pair P).Allows S (Z ⊗ₖ Zᴴ) := h.read_pair H hm
  have all (n : ℕ) (hn : 0 < n) : (P.pair P).Allows S ((Z ^ n) ⊗ₖ (Zᴴ ^ n)) := by
    induction n,hn using Nat.le_induction with
    | base => simpa only [pow_one] using hz
    | succ n _ ih =>
      rw [pow_succ, pow_succ, Matrix.mul_kronecker_mul]
      exact ih.mul hz
  obtain ⟨n,hn,hb,ht⟩ := diag_moment h.sectors _ hf
  refine ⟨n,hn,hb,?_⟩
  have hw := (all n hn).left
  rw [left_tensor, ← conjTranspose_pow, trace_conjTranspose] at hw
  have hv : P.Allows S ((star (trace (Z ^ n)))⁻¹ •
      (star (trace (Z ^ n)) • Z ^ n)) := OpenCone.smul hw _
  rw [inv_smul_smul₀ (star_ne_zero.mpr ht), diag_pos_pow h.sectors _ _ hn] at hv
  exact hv

end Holant.Pauli.Display
