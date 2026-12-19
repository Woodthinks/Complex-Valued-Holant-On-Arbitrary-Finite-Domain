import Holant.MachineFuseJoin
import Holant.ClassicalGrid

/-!
# Reading a virtual position by one exchange

A partial transpose of a permuted swap implements, on operator
vectors, the unnormalized projection onto the represented algebra.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot
open Matrix Channel
open scoped Kronecker
variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

def readExchange (G : Op (X × X)) : Op (X × X) :=
  Register.reverseLast (flipGate (Equiv.prodComm X X) * G)

theorem read_formula (E F : I → Op X) (M : Op X) :
    readExchange (∑ i, E i ⊗ₖ F i) *ᵥ pack M =
      pack (∑ i, trace (E i * M) • F i) := by
  ext ⟨x,y⟩
  change (∑ z : X × X, readExchange _ (x,y) z * M z.1 z.2) =
    (∑ i, trace (E i * M) • F i) x y
  simp only [readExchange,Register.reverseLast,Matrix.of_apply,flip_mul,Equiv.prodComm_apply]
  simp only [Matrix.sum_apply,
    Matrix.kroneckerMap_apply,Prod.snd_swap,Prod.fst_swap,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem read_slot (U : Matrix X (A × B) ℂ) (M : Op X) (R : Op A)
    (hs : ∀ N : Op A, trace (action U N * M) = trace (N * R)) :
    readExchange (expand (U ⊗ₖ U) (flipGate (swapLeft A B))) *ᵥ pack M =
      pack (action U R) := by
  let E := fun p : A × A => action U (Matrix.single p.1 p.2 1)
  let F := fun p : A × A => action U (Matrix.single p.2 p.1 1)
  have he : expand (U ⊗ₖ U) (flipGate (swapLeft A B)) = ∑ i, E i ⊗ₖ F i := by
    rw [opposite,Fintype.sum_prod_type]
  rw [he,read_formula]
  congr 1
  have hv : R = ∑ a : A, ∑ d : A, R d a • Matrix.single d a 1 := by
    rw [Finset.sum_comm]
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single R
  simp only [E,F,Fintype.sum_prod_type,hs,Matrix.trace_single_mul,one_smul]
  exact (by simpa only [map_sum,map_smul] using congrArg (action U) hv.symm)

theorem multiply_left (W M : Op X) :
    (W ⊗ₖ (1 : Op X)) *ᵥ pack M = pack (W * M) := by
  ext ⟨x,y⟩
  change (∑ z : X × X, (W ⊗ₖ (1 : Op X)) (x,y) z * M z.1 z.2) = (W * M) x y
  simp [Fintype.sum_prod_type,Matrix.one_apply,Matrix.mul_apply]

end Holant.Pauli.Slot
