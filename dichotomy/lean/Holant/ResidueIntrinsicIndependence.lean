import Holant.ResidueIntrinsicFaithful
import Holant.ResidueIntrinsicWitness

/-! A non-scalar correlation at one position forces dependence on the
other positions. Its support can be minimized before choosing a basis. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

theorem test_product {Y : Type} [Fintype Y] (R A : Op X) (S B : Op Y) :
    test (R ⊗ₖ S) (A ⊗ₖ B) = test R A * test S B := by
  simp only [test_formula,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  exact Finset.sum_congr rfl fun c _ => by ring

theorem independent_product (h : Ready f) (out : j ∉ s) (dim : 1 < h.ranks.dim j)
    (ind : h.ranks.independent j s) :
    star f ⬝ᵥ (kron (select P (insert j s)) *ᵥ f) =
    (star f ⬝ᵥ (kron (select P {j}) *ᵥ f)) * (star f ⬝ᵥ (kron (select P s) *ᵥ f)) := by
  rw [marginal_insert f P out,h.product _ out dim ind,test_product,
    marginal f P (one D j) (P j) (fun _ _ => (Finset.prod_singleton _ _).symm),
    marginal f P (view D s) (kron (fun i : s => P i))]
  exact fun x y => Finset.prod_attach s (fun i => P i (x i) (y i))

theorem correlation_dependent (h : Ready f) (out : j ∉ s) (dim : 1 < h.ranks.dim j)
    (testAt : star f ⬝ᵥ (kron (select P {j}) *ᵥ f) ≠ 0 →
      ∃ c : ℂ,kron (select P {j}) *ᵥ f = c • f)
    (ns : ∀ c : ℂ,P j ≠ c • 1)
    (live : star f ⬝ᵥ (kron (select P (insert j s)) *ᵥ f) ≠ 0) :
    h.ranks.dependent j s := by
  rcases h.ranks.either j s out with ind|dep
  · rw [independent_product f P h out dim ind] at live
    obtain ⟨c,hc⟩ := testAt (left_ne_zero_of_mul live)
    exact (ns c (eigen_single f P h j hc)).elim
  · exact dep

theorem scalar_of_full (full : (reduced f (view D s)).PosDef)
    (testOn : star f ⬝ᵥ (kron (select P s) *ᵥ f) ≠ 0 →
      ∃ c : ℂ,kron (select P s) *ᵥ f = c • f)
    (live : star f ⬝ᵥ (kron (select P s) *ᵥ f) ≠ 0) :
    ∃ c : ℂ,kron (fun i : s => P i) = c • 1 := by
  obtain ⟨c,hc⟩ := testOn live
  exact ⟨c,eigen_word f P full hc⟩

end Holant.Pauli.Change.Observation
