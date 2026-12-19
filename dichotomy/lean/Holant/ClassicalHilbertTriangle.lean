import Holant.ClassicalHilbert
import Holant.ClassicalTriangle

/-!
# Triangle evaluation inside a tensor factor

The ordinary multiplication tensor restricts to the multiplication
tensor on a factor with a single explicit normalization. All spectator
coordinates disappear by a cyclic trace.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Hilbert

open Triangle

variable {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {U : Matrix X (A × B) ℂ}

def triple (W : Matrix (X × X) (A × A) ℂ) := (W ⊗ₖ (Wᴴ)ᵀ) ⊗ₖ W

omit [Fintype A] [DecidableEq A] in
theorem coefficient (W : Matrix (X × X) (A × A) ℂ) (i j k : A × A) (R T L : Op X)
    (hi : W.col i = pack R) (hj : W.col j = pack T) (hk : W.col k = pack L) :
    ((triple W)ᴴ *ᵥ ket X) ((i,j),k) = trace (Rᴴ * T * Lᴴ) := by
  have ei (x y : X) : W (x,y) i = R x y := congrFun hi (x,y)
  have ej (x y : X) : W (x,y) j = T x y := congrFun hj (x,y)
  have ek (x y : X) : W (x,y) k = L x y := congrFun hk (x,y)
  simp only [ket,Matrix.mulVec_sum,Matrix.mulVec_single_one,Finset.sum_apply,Matrix.col_apply,
    Matrix.conjTranspose_apply,triple,legs,Matrix.kronecker_apply,Matrix.transpose_apply,
    star_mul',star_star,ei,ej,ek,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Finset.sum_mul]

theorem base (i j k : A × A) :
    ket A ((i,j),k) = trace ((Splitting.unit i)ᴴ * Splitting.unit j * (Splitting.unit k)ᴴ) := by
  have e (p : A × A) : (1 : Op (A × A)).col p = pack (Splitting.unit p) := by
    ext ⟨x,y⟩
    change (1 : Op (A × A)) (x,y) p = Matrix.single p.1 p.2 (1 : ℂ) x y
    obtain ⟨a,b⟩ := p
    simp [Matrix.one_apply,Matrix.single_apply,ite_and,eq_comm]
  simpa only [triple,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one,
    Matrix.one_mulVec] using coefficient 1 i j k _ _ _ (e i) (e j) (e k)

theorem shrink [Nonempty B] (hu : Uᴴ * U = 1) :
    (triple (lift U))ᴴ *ᵥ ket X = factor B • ket A := by
  have ht : triple (lift U) = (factor B * factor B * factor B) • triple (raw U) := by
    simp only [triple,lift,Matrix.conjTranspose_smul,real,Matrix.transpose_smul,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,mul_assoc]
  ext ⟨⟨i,j⟩,k⟩
  rw [ht,Matrix.conjTranspose_smul,star_mul',star_mul',real,Matrix.smul_mulVec,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,coefficient _ _ _ _ _ _ _ (column U i)
      (column U j) (column U k),action_star,action_star,action_mul hu,action_mul hu,
      preserves hu,base]
  calc
    _ = factor B * trace ((Splitting.unit i)ᴴ * Splitting.unit j * (Splitting.unit k)ᴴ) * (factor B * factor B * (Fintype.card B : ℂ)) := by ring
    _ = _ := by rw [unit,mul_one]

omit [Fintype X] [DecidableEq X] [DecidableEq A] in
theorem middle (W : Matrix (X × X) (A × A) ℂ) (E : Op (A × A)) :
    (expand W E)ᵀ = expand (Wᴴ)ᵀ Eᵀ := by
  rw [expand,expand,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.conjTranspose_conjTranspose]

theorem restriction [Nonempty B] (hu : Uᴴ * U = 1) :
    expand (triple (lift U))ᴴ (state X) = (factor B * factor B) • state A := by
  rw [expand,state,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    shrink hu,star_smul,real]
  ext x y
  simp only [state,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem trace_cell [Nonempty B] (hu : Uᴴ * U = 1) {I : Type}
    (E : I → Op (A × A)) (i j k : I) :
    trace (cell (fun s => expand (lift U) (E s)) i j k * state X) =
      factor B * factor B * trace (cell E i j k * state A) := by
  have he : cell (fun s => expand (lift U) (E s)) i j k =
      expand (triple (lift U)) (cell E i j k) := by
    rw [cell,cell,middle,triple,expand_pair,expand_pair]
  rw [he,expand,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc (cell E i j k)]
  have ht := restriction hu
  rw [expand,Matrix.conjTranspose_conjTranspose] at ht
  rw [ht,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

end Slot.Hilbert

end Holant.Pauli

