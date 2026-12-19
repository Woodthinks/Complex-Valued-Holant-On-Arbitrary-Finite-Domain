import Holant.ClassicalMassObserve
import Holant.ClassicalMassBlock
import Holant.ClassicalDisplay

/-!
# The ordinary table for adjoining one observed label

Each entry is a closed positive test at a pair of full classical
controls. Ignored labels contribute only bounded integer repetitions
to either marginal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}

abbrev pure {X : Type} (f : X → ℂ) := vecMulVec f (star f)

def observation (E : ∀ i, J i → Op (B i)) (f : Config B → ℂ) (s : Finset I)
    (a : Config J) := trace (see E s a * pure f)

def pair (E : ∀ i, J i → Op (B i)) (f : Config B → ℂ) (s : Finset I) (i : I)
    (a b : Config J) := trace (see E s a * (see E {i} b * pure f))

omit [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)] in
theorem pair_pos (h : ∀ i, Sectors (E i)) (s : Finset I) {i : I} (hi : i ∉ s)
    (a b : Config J) : 0 ≤ pair E f s i a b := by
  let W := see E s a * see E {i} b
  have hw : W * Wᴴ = W := by
    unfold W
    rw [Matrix.conjTranspose_mul,adj h,adj h,← (ordered s hi a b).eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc (see E s a) (see E {i} b) (see E s a),
      ← (ordered s hi a b).eq,← Matrix.mul_assoc,idem h,Matrix.mul_assoc,idem h]
  rw [pair,← Matrix.mul_assoc]
  have hu := Matrix.posSemidef_self_mul_conjTranspose W
  rw [hw] at hu
  exact expectation_nonneg hu
    (Matrix.posSemidef_vecMulVec_self_star f)

theorem replicated (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (∑ j, E i j))
    (s : Finset I) :
    (∑ a, see E s a) * pure f = (copies J s : ℂ) • pure f := by
  rw [pure,Matrix.mul_vecMulVec,sum_see (fun i => (hs i).fixed)]
  ext x y
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem row_value (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (∑ j, E i j))
    (s : Finset I) (i : I) (a : Config J) :
    row (pair E f s i) a = copies J {i} * observation E f s a := by
  simp only [row,pair,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,replicated hs,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,observation]

theorem col_value (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (∑ j, E i j))
    (s : Finset I) {i : I} (hi : i ∉ s) (b : Config J) :
    col (pair E f s i) b = copies J s * observation E f {i} b := by
  have hh (a : Config J) : pair E f s i a b = trace (see E {i} b * (see E s a * pure f)) := by
    rw [pair,← Matrix.mul_assoc,(ordered s hi a b).eq,Matrix.mul_assoc]
  simp only [col,hh,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,replicated hs,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,observation]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}

theorem partial_gate (H : Physical S) (h : ∀ i, Sectors (E i))
    (hc : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
    (s : Finset I) :
    ((arena P).pair (arena P)).Allows S (Register.control (family E) (see E s)) := by
  have hv (i : I) : ((P i).pair (P i)).Allows S (Register.control (E i) (part E s i)) := by
    by_cases hi : i ∈ s
    · rw [show part E s i = E i by funext j; simp [part,hi]]
      exact hc i
    have hg := (Display.Code.one (P := P i) (E := E i) ⟨h i,hc i⟩ H).pair
      (Placement.allows_one (P := P i) H.identity H.ports)
    rw [Display.diag_one] at hg
    have ht : Register.control (E i) (part E s i) = (∑ j, E i j) ⊗ₖ (1 : Op (B i)) := by
      ext ⟨a,x⟩ ⟨b,y⟩
      simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul,
        part,ite_eq_right hi]
    rw [ht]
    exact hg
  have ht : Register.control (family E) (see E s) =
      (kron (fun i => Register.control (E i) (part E s i))).submatrix (zip B B) (zip B B) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [Register.control,see,family,kron,Matrix.sum_apply,Matrix.of_apply,Matrix.submatrix_apply,
      Matrix.kronecker_apply,Fintype.prod_sum,← Finset.prod_mul_distrib]
    rfl
  rw [ht]
  exact (arena_pair P P).move (kron_gate H _ hv)

theorem joint_test (H : Physical S) (h : ∀ i, Sectors (E i))
    (hc : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
    (hf : Available P S f) (s : Finset I) (i : I) :
    Reader.Pass (Reader.controlled (family E) (family E) (pair E f s i)) := by
  have ho : (arena P).Allows S 1 := Placement.allows_one H.identity H.ports
  have hg := (partial_gate H h hc {i}).mul (ho.pair hf.whole)
  have ht : Register.control (family E) (see E {i}) *
      ((1 : Op (Config B)) ⊗ₖ pure f) =
      Register.control (family E) (fun b => see E {i} b * pure f) := by
    simp only [Register.control,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  rw [ht] at hg
  exact compare_test H (partial_gate H h hc s) hg

end Mass

end Holant.Pauli

