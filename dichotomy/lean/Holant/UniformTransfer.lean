import Holant.UniformIntegral
import Holant.UniformFieldWrite
import Holant.UniformShapeWrite
import Holant.UniformRowsWrite
import Holant.HardAlternative

/-! Returning to exact evaluation. The residue machine is fixed before
the language, its coefficient field and the graph are chosen. The
language-specific part constructs its input and reconstructs the answer. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Integral Channel.Filtration Encoding
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {k : ℕ}

theorem transfer (algorithm : UniformEvaluation D k)
    (b : ∀ i : F.Label,F.degree i ≤ k) (h : Many.MatchedOnCovers F)
    (T : Integral.Model F) : ∃ N : ℕ, Uniform T (fun _ p => N < p) := by
  obtain ⟨N,A,P,run⟩ := algorithm
  refine ⟨N,?_⟩
  intro X enc G p K prime field fin dec char ρ e hi _ ops values positive large
  let bound := fun (x : X) (v : Fin (G x).vertices) => b ((G x).graph.label v)
  let code := fun x => encode (e.slot x) (reshape (G x) (bound x))
    (inputsEquiv (G x) (bound x) (K x) (entries T (ρ x) (G x)))
  have write : Computes enc code :=
    (fieldWrite e ops).field ((shapeWrite G b hi).field (rowWrite T G b ρ e hi ops values))
  let ans := fun x => unary (e.slot x (network T (ρ x) (G x))).val
  have evaluate : InFP code ans := by
    refine ⟨A,P,fun x => ?_⟩
    have good : Admissible (G x) (p x) (entries T (ρ x) (G x)) :=
      admissible_of_language T (ρ x) (G x) h
    obtain ⟨time,cost,correct⟩ := run (e.slot x) (prime x).out (large x)
      (G x) (bound x) _ (positive x) good
    refine ⟨time,cost.trans (P.eval_mono (encode_size (e.slot x) (reshape (G x) (bound x))
      (inputsEquiv (G x) (bound x) (K x) (entries T (ρ x) (G x))))),?_⟩
    exact correct
  have read : Computes code ans := evaluate.builds
  exact read.read id write

theorem easy (algorithm : UniformEvaluation D k)
    (b : ∀ i : F.Label,F.degree i ≤ k) (h : Many.MatchedOnCovers F) : Easy F := by
  obtain ⟨N,prog⟩ := transfer algorithm b h (Integral.model F)
  exact Uniform.easy prog (Sparse.of_prime_threshold (N := N) (fun _ _ _ _ large => large))

/-- The uniform good-prime evaluator suffices for the complete
fixed-language dichotomy, including the fixed hard restriction. -/
theorem full_of_uniform
    (algorithm : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (k : ℕ),
      UniformEvaluation D k) : FullDichotomy := by
  apply full_iff_easy.mpr
  intro V _ _ _ L passes
  obtain ⟨k,b⟩ := exists_format_arity_bound L
  exact easy (algorithm V k) b (Many.matched_of_directed passes)

end Holant.Oracle.Modular.UniformResidue
