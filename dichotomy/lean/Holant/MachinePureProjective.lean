import Holant.ClassicalTensor
import Holant.ClassicalCartesian

/-!
# A projective group basis at an arbitrary subset of slots

The composite basis is indexed by the dependent product of the
individual groups. Its equality projector on matrix positions agrees
with the tensor product of the wired local equalities.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Channel Matrix Change Assembly Conditional

variable {I : Type} [Fintype I] [DecidableEq I] {D G : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i, Projective (D i) (G i))

omit [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)] in
theorem trace_all (U : ∀ i, Op (D i)) : trace (kron U) = ∏ i, trace (U i) := by
  simp only [Matrix.trace,Matrix.diag_apply,kron,Matrix.of_apply,Fintype.prod_sum]

omit [∀ i, Nonempty (D i)] in
theorem all_unit (p : Config G) :
    (kron fun i => (T i).U (p i))ᴴ * (kron fun i => (T i).U (p i)) = 1 :=
  kron_iso _ (fun i => (T i).unit (p i))

def batch : Projective (Config D) (Config G) where
  U p := kron fun i => (T i).U (p i)
  unit := all_unit T
  closed p q := by
    choose c hc he using fun i => (T i).closed (p i) (q i)
    refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr fun i _ => hc i,?_⟩
    rw [kron_mul]
    ext
    simp only [kron,Matrix.of_apply,he,Matrix.smul_apply,smul_eq_mul,
      Finset.prod_mul_distrib,Pi.add_apply]
  off p hp := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    rw [trace_all]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((T i).off _ hi)
  basis := trace_basis _ (all_unit T) (by
    intro p q hp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    rw [kron_star,kron_mul,trace_all]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((T i).orthogonal hi)) (by
      rw [Fintype.card_pi,Fintype.card_pi,← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (T i).cardinality)

theorem batch_line (p : Config G) :
    (batch T).lineProjector p =
      (family (fun i => (T i).lineProjector) p).submatrix (zip D D) (zip D D) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  change (Fintype.card (Config D) : ℂ)⁻¹ *
    ((∏ i, (T i).U (p i) (x i) (y i)) * star (∏ i, (T i).U (p i) (a i) (b i))) =
      ∏ i, (Fintype.card (D i) : ℂ)⁻¹ * ((T i).U (p i) (x i) (y i) * star ((T i).U (p i) (a i) (b i)))
  rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib,star_prod,
    Finset.prod_mul_distrib,Finset.prod_mul_distrib]

theorem batch_copy :
    Register.control (batch T).lineProjector (batch T).lineProjector =
      (Register.control (family (fun i => (T i).lineProjector))
        (family (fun i => (T i).lineProjector))).submatrix
          ((zip D D).prodCongr (zip D D)) ((zip D D).prodCongr (zip D D)) := by
  ext p q
  simp only [Register.control,batch_line,Matrix.sum_apply,Matrix.submatrix_apply]
  rfl

end Holant.Pauli.Projective
