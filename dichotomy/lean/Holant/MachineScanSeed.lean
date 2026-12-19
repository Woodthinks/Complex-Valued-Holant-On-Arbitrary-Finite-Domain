import Holant.MachineScanFour

/-! The sector-selected ket with three auxiliary copies. Rows are
kept in physical order. Auxiliary columns are traced out at the end. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


abbrev Blank (X : Type) := Pair X × (Unit × X)

def ket (f : X → K) : Matrix X Unit K := Matrix.of fun i _ => f i

def raw (Q : Matrix (Pair X) (Pair X) K) (f : X → K) :
    Matrix (Four X) (Blank X) K :=
  quad Q * ((1 : Matrix (Pair X) (Pair X) K) ⊗ₖ (ket f ⊗ₖ (1 : Matrix X X K)))

def stage (Q B : Matrix (Pair X) (Pair X) K) (f : X → K) :
    Matrix (Four X) (Blank X) K :=
  ((1 : Matrix (Pair X) (Pair X) K) ⊗ₖ B) * raw Q f

def seed (P : Matrix X X K) (B : Matrix (Pair X) (Pair X) K) (f : X → K) :
    Matrix (Four X) (Blank X) K :=
  (P ⊗ₖ P) ⊗ₖ (B * ((P * ket f) ⊗ₖ P))

theorem branches {E : I → Matrix X X K}
    (hi : ∀ i, E i * E i = E i) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (B : Matrix (Pair X) (Pair X) K) (f : X → K) :
    stage (∑ i, E i ⊗ₖ E i) B f = ∑ i, seed (E i) B f := by
  rw [stage,raw,expanded hi ho,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.mul_one,Matrix.one_mul,seed]

omit [DecidableEq X] in
theorem outer (P : Channel.Op X) (f : X → ℂ) :
    (P * ket f) * (P * ket f)ᴴ = vecMulVec (P *ᵥ f) (star (P *ᵥ f)) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique,
    Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,ket,Matrix.of_apply,Pi.star_apply]

variable {E : I → Channel.Op X} {B : Channel.Op (Pair X)}

omit [Fintype I] [DecidableEq X] in
theorem distinct (h : Conditional.Sectors E) {i j : I} (ne : i ≠ j) (f : X → ℂ) :
    seed (E i) B f * (seed (E j) B f)ᴴ = 0 := by
  rw [seed,seed,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.adj,h.orth i j ne,
    Matrix.zero_kronecker,Matrix.zero_kronecker]

omit [Fintype I] [DecidableEq X] in
theorem diagonal (h : Conditional.Sectors E) (b : Bᴴ = B) (i : I) (f : X → ℂ) :
    seed (E i) B f * (seed (E i) B f)ᴴ = (E i ⊗ₖ E i) ⊗ₖ
      (B * (vecMulVec (E i *ᵥ f) (star (E i *ᵥ f)) ⊗ₖ E i) * B) := by
  rw [seed,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.adj,h.idem,
    Matrix.conjTranspose_mul,b,← Matrix.mul_assoc,Matrix.mul_assoc B,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.adj,h.idem,outer]

theorem paired (h : Conditional.Sectors E) (b : Bᴴ = B) (f : X → ℂ) :
    stage (Register.control E E) B f * (stage (Register.control E E) B f)ᴴ =
    ∑ i, (E i ⊗ₖ E i) ⊗ₖ (B * (vecMulVec (E i *ᵥ f) (star (E i *ᵥ f)) ⊗ₖ E i) * B) := by
  classical
  rw [Register.control,branches h.idem h.orth,Matrix.conjTranspose_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),diagonal h b]
  exact fun j _ ne => distinct h ne.symm f

end Holant.Oracle.Chart.Purify
