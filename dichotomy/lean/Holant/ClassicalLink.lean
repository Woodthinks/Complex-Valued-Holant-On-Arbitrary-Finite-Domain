import Holant.ClassicalLineRead

/-!
# A trace circuit for two Pauli coefficients

From an operator D and two copies of a registered system the circuit
returns the complete table |tr(D U_s U_t)|², modulo its common known
normalization. It acts on the physical matrix positions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Link

open Mixing Triangle

variable {X I : Type} [Fintype X] [DecidableEq X]
  {ι : Type} {β : ι → Type} {Γ : TypedReturns β}
  {a b : Tag β X}

def swap (X : Type) : ((X × X) × (X × X)) ≃ ((X × X) × (X × X)) :=
  ((weave X X X X).trans ((Equiv.refl (X × X)).prodCongr (Equiv.prodComm X X))).trans
    (weave X X X X)

omit [Fintype X] [DecidableEq X] in
theorem swap_layout (a b : Tag β X) :
    Arrange ((a.pair b).pair (a.pair b)) ((a.pair b).pair (a.pair b)) (swap X) :=
  .seq (.seq (weave_layout _ _ _ _) (.parallel (.same _) (.swap _ _))) (weave_layout _ _ _ _)

theorem prepare (A : Op X) :
    (A ⊗ₖ (1 : Op X)) * wire X * (A ⊗ₖ (1 : Op X))ᴴ = outer A := by
  have he : (A ⊗ₖ (1 : Op X)) * wire X = vecMulVec (pack A) (star (pack (1 : Op X))) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    change _ = A i j * star ((1 : Op X) u v)
    simp [wire,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,delta]
  rw [he,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  have ht : (A ⊗ₖ (1 : Op X)) *ᵥ pack (1 : Op X) = pack A := by
    funext ⟨i,j⟩
    change ((A ⊗ₖ (1 : Op X)) *ᵥ (fun p => (1 : Op X) p.1 p.2)) (i,j) = A i j
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]
  rw [ht]
  rfl

def ket (D : Op X) : ((X × X) × (X × X)) → ℂ :=
  fun p => star (D p.2.2 p.1.1) * delta p.2.1 p.1.2

def state (D : Op X) := vecMulVec (ket D) (star (ket D))

omit [Fintype X] in
theorem state_eq (D : Op X) :
    state D = (outer Dᴴ ⊗ₖ wire X).submatrix (swap X) (swap X) := by
  ext ⟨⟨u,v⟩,⟨x,y⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  change (star (D y u) * delta x v) * star (star (D d a) * delta c b) =
    (star (D y u) * star (star (D d a))) * (delta x v * delta c b)
  rw [star_mul,delta_star]
  ring

theorem state_mem {D : Op X} (hd : D ∈ Γ.gates a) (hw : wire X ∈ Γ.gates (a.pair b)) :
    state D ∈ Γ.gates ((a.pair b).pair (a.pair b)) := by
  have hh := Γ.pair _ (Γ.adj _ hd) _ (Γ.one (a := b))
  have he := Γ.mul _ (Γ.mul _ hh _ hw) _ (Γ.adj _ hh)
  rw [prepare] at he
  rw [state_eq]
  exact Γ.order (swap_layout _ _) _ (Γ.pair _ he _ hw)

def product (A B : Op X) : ((X × X) × (X × X)) → ℂ :=
  fun p => A p.1.1 p.1.2 * B p.2.1 p.2.2

omit [Fintype X] [DecidableEq X] in
theorem pair_formula (A B : Op X) :
    outer A ⊗ₖ outer B = vecMulVec (product A B) (star (product A B)) := by
  ext ⟨⟨u,v⟩,⟨w,z⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  change (A u v * star (A a b)) * (B w z * star (B c d)) =
    (A u v * B w z) * star (A a b * B c d)
  rw [star_mul]
  ring

theorem contraction (D A B : Op X) :
    star (ket D) ⬝ᵥ product A B = trace (D * (A * B)) := by
  rw [Matrix.trace_mul_comm]
  simp only [ket,product,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,delta_star,
    star_star,trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single y]
  · simp only [delta,↓reduceIte,mul_one,mul_comm]
  · intro z _ hz
    simp [delta,hz]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem value (D A B : Op X) :
    trace ((outer A ⊗ₖ outer B) * state D) =
      (Complex.normSq (trace (D * (A * B))) : ℂ) := by
  rw [pair_formula,state,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul,
    dotProduct_comm (product A B),contraction,smul_eq_mul,← Complex.mul_conj,mul_comm]
  apply congrArg (trace (D * (A * B)) * ·)
  rw [← contraction]
  simp only [dotProduct,Complex.star_def,map_sum,map_mul,Complex.conj_conj,Pi.star_apply,mul_comm]

end Link

end Holant.Pauli

