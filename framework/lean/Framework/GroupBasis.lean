import Framework.Commutant
import Framework.PairRank
import Framework.Characters

/-! The regular-representation criterion for a projective group basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Framework
open Matrix
open scoped Kronecker ComplexConjugate

namespace Translation
variable {I : Type} [Group I] [Fintype I] [DecidableEq I]

theorem law : FiniteAction.Law (left (I := I)) := by
  intro a b
  ext i j
  simp [Matrix.mul_apply,left,mul_ite,mul_assoc]

omit [Fintype I] in
theorem unit : left (1 : I) = 1 := by
  ext
  simp [left,Matrix.one_apply]

theorem character (a : I) (ha : a ≠ 1) : trace (left a) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : i ≠ a*i := fun e => ha (mul_right_cancel (e.symm.trans (one_mul i).symm))
  simp [Matrix.diag_apply,left,h]

end Translation

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

namespace CapBasis
variable (B : CapBasis ℂ D I)

theorem left_entry (M : Matrix D D ℂ) (i j : I) :
    (B.analysis * ((M ⊗ₖ (1 : Matrix D D ℂ)) * B.synth)) i j =
      B.coeff (M * B.L j) i := by
  have h (a b : D) :
      ((M ⊗ₖ (1 : Matrix D D ℂ)) * B.synth) (a,b) j = (M*B.L j) a b := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp [synth,Matrix.one_apply,Matrix.mul_apply,ite_mul,mul_ite]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [h,analysis,of_apply,coeff,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem left_trace (M : Matrix D D ℂ) :
    ∑ i, B.coeff (M * B.L i) i = trace M * (Fintype.card D : ℂ) := by
  have he : trace (B.analysis * ((M ⊗ₖ (1 : Matrix D D ℂ)) * B.synth)) =
      ∑ i, B.coeff (M*B.L i) i := by simp only [Matrix.trace,diag_apply,left_entry]
  rw [← he,trace_mul_cycle',← Matrix.mul_assoc,synth_analysis,Matrix.one_mul,
    trace_kronecker,trace_one]

variable [Group I]

structure GroupLaw (B : CapBasis ℂ D I) : Prop where
  unit : B.L 1 = 1
  product : ∀ i j, ∃ c : ℂ, c*conj c=1 ∧ B.L i * B.L j = c • B.L (i*j)

variable {B}

theorem GroupLaw.trace_zero [Nonempty D] (h : B.GroupLaw) {i : I} (hi : i ≠ 1) :
    trace (B.L i) = 0 := by
  have hn : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (mul_eq_zero.mp (show trace (B.L i) * (Fintype.card D : ℂ) = 0 from ?_)).resolve_right hn
  rw [← B.left_trace]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c,_,hc⟩ := h.product i j
  have ne : i*j ≠ j := fun e => hi (mul_right_cancel (e.trans (one_mul j).symm))
  rw [hc,coeff_line]
  simp [ne]

theorem GroupLaw.sharp_law (h : B.GroupLaw) :
    FiniteAction.Law (sharp ∘ B.L) := by
  intro i j
  obtain ⟨c,hc,eq⟩ := h.product i j
  simp only [Function.comp_apply,← sharp_mul,eq,sharp_scale,hc,one_smul]

theorem GroupLaw.sharp_one (h : B.GroupLaw) :
    (sharp ∘ B.L) 1 = 1 := by
  rw [Function.comp_apply,h.unit,sharp,Matrix.map_one conj (map_zero _) (map_one _),
    Matrix.one_kronecker_one]

theorem GroupLaw.same_character [Nonempty D] (h : B.GroupLaw) (i : I) :
    trace ((sharp ∘ B.L) i) = trace (Translation.left i) := by
  by_cases hi : i=1
  · subst i
    rw [h.sharp_one,Translation.unit,trace_one,trace_one,Fintype.card_prod,B.card,sq]
  · rw [Translation.character i hi,Function.comp_apply,sharp,trace_kronecker,
      h.trace_zero hi,zero_mul]

/-- The regular coordinates exist over ℂ. Explicit inverse matrices
implement the equivalence, using the finite-character argument. -/
theorem GroupLaw.coordinates [Nonempty D] (h : B.GroupLaw) :
    ∃ e : Matrix (D × D) (D × D) ℂ ≃ₗ[ℂ] Matrix I I ℂ,
      ∀ i, e (sharp (B.L i)) = Translation.left i := by
  obtain ⟨X,Y,p,q,m⟩ := FiniteAction.equiv_of_character h.sharp_law Translation.law
    h.sharp_one Translation.unit h.same_character
  refine ⟨{ toFun := fun M => Y*M*X
            invFun := fun N => X*N*Y
            map_add' := by intro M N; rw [Matrix.mul_add,Matrix.add_mul]
            map_smul' := by intro c M; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
            left_inv := ?_
            right_inv := ?_ }, m⟩
  · intro M
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p,Matrix.one_mul,Matrix.mul_assoc,p,Matrix.mul_one]
  · intro N
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,q,Matrix.one_mul,Matrix.mul_assoc,q,Matrix.mul_one]

theorem GroupLaw.regular [Nonempty D] (h : B.GroupLaw)
    {C : Type} (X : C → Matrix D D ℂ) (supply : B.Supplied X) :
    ∃ e : Matrix (D × D) (D × D) ℂ ≃ₗ[ℂ] Matrix I I ℂ,
      (∀ i, e (sharp (B.L i)) = Translation.left i) ∧
      ((∀ a, ∃ (i : I) (z : ℂ), X a = z • B.L i) ↔
        Module.finrank ℂ (doubled X) = Fintype.card D ^ 2) ∧
      (Module.finrank ℂ (doubled X) = Fintype.card D ^ 2 ↔
        ∀ M ∈ doubled X, ∀ b, e M*Translation.right b = Translation.right b*e M) := by
  obtain ⟨e,he⟩ := h.coordinates
  exact ⟨e,he,B.regular_test X supply,B.commutant_test X e he supply⟩

end CapBasis
end Holant.Framework
