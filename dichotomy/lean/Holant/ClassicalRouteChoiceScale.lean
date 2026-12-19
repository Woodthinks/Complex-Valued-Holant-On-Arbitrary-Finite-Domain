import Holant.ClassicalPeriodChoice

/-! An arbitrary coherent representative of a pure return has inverse
proportional to the actual inverse coefficient. This includes a trace
representative when the same row admits both descriptions. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {X K : Type} [Field K]

theorem conjugation_inverse_smul {M N M' N' : Matrix X X K}
    (hM : M ≠ 0) (hN : N ≠ 0) (he : C M N = C M' N') :
    ∃ s : K, s ≠ 0 ∧ N' = s • N := by
  have hentry {A : Matrix X X K} (ha : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  obtain ⟨i, j, hm⟩ := hentry hM
  obtain ⟨k, l, hn⟩ := hentry hN
  have he' (u v : X) : M i j * N u v = M' i j * N' u v :=
    congrArg (fun A : MapOn X K => A (i,v) (j,u)) he
  have hm' : M' i j ≠ 0 := fun hz =>
    (mul_ne_zero hm hn) (by rw [he' k l, hz, zero_mul])
  refine ⟨M i j / M' i j, div_ne_zero hm hm', Matrix.ext fun u v => ?_⟩
  change N' u v = (M i j / M' i j) * N u v
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hm').mpr (by rw [mul_comm, ← he' u v])

variable [Fintype X] {P M N : Op X} {A : Map X X}

private theorem support_smul_of_conjugation_eq_product (hp : Support P)
    (h : C M N = Z P P) : ∃ s : ℂ, s ≠ 0 ∧ P = s • N := by
  have he := congrArg partialTrace h
  rw [C, partial_conjugation, partial_Z hp] at he
  have ht : M.trace ≠ 0 := fun hz => by
    have htrace := congrArg Matrix.trace he
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_transpose, hz, zero_mul,
      inv_mul_cancel₀ hp.unit] at htrace
    exact zero_ne_one htrace
  refine ⟨P.trace * M.trace, mul_ne_zero hp.unit ht, ?_⟩
  have hscale : Pᵀ = (P.trace * M.trace) • Nᵀ := by
    calc
      Pᵀ = P.trace • (P.trace⁻¹ • Pᵀ) := by
        rw [smul_smul, mul_inv_cancel₀ hp.unit, one_smul]
      _ = (P.trace * M.trace) • Nᵀ := by rw [← he, smul_smul]
  simpa only [Matrix.transpose_transpose, Matrix.transpose_smul] using congrArg Matrix.transpose hscale

theorem Choice.inverse_smul_of_pure (c : Choice P A) (h : Pure P P M N)
    (hA : A = C M N) : ∃ s : ℂ, s ≠ 0 ∧ c.inverse = s • N := by
  rcases c.law with hconj | ⟨hprod, _, hinv⟩
  · have hM : M ≠ 0 := fun hz =>
      c.anchor.unit (by rw [← h.right, hz, Matrix.zero_mul, Matrix.trace_zero])
    have hN : N ≠ 0 := fun hz =>
      c.anchor.unit (by rw [← h.right, hz, Matrix.mul_zero, Matrix.trace_zero])
    exact conjugation_inverse_smul hM hN (hA.symm.trans hconj)
  · rw [hinv]
    exact support_smul_of_conjugation_eq_product c.anchor (hA.symm.trans hprod)

theorem Choice.inverse_smul_of_product (c : Choice P A) (hA : A = Z P P) :
    ∃ s : ℂ, s ≠ 0 ∧ c.inverse = s • P := by
  rcases c.law with hconj | ⟨_, _, hinv⟩
  · obtain ⟨s, hs, he⟩ := support_smul_of_conjugation_eq_product c.anchor (hconj.symm.trans hA)
    refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
    calc
      c.inverse = s⁻¹ • (s • c.inverse) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = s⁻¹ • P := congrArg (s⁻¹ • ·) he.symm
  · exact ⟨1, one_ne_zero, by rw [hinv, one_smul]⟩

end Holant.Pauli.Route
