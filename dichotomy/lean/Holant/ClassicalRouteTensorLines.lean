import Holant.ClassicalKron

/-! Two nonzero product operators on the same slots have the same
individual lines when they agree up to one scalar. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change

open Matrix Holant.Channel
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}

theorem kron_factor_line (U V : ∀ i, Op (X i)) (hV : ∀ i, V i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (h : kron U = c • kron V) (i : I) : ∃ d : ℂ, d ≠ 0 ∧ U i = d • V i := by
  have live (j : I) : ∃ a b, V j a b ≠ 0 := by
    by_contra! h
    exact hV j (Matrix.ext h)
  choose a b hb using live
  have e := congrArg (fun M : Op (Config X) => M a b) h
  simp only [kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul] at e
  have hU : ∀ j, U j (a j) (b j) ≠ 0 := by
    have p : c * (∏ j, V j (a j) (b j)) ≠ 0 :=
      mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j _ => hb j)
    rw [← e] at p
    exact fun j => Finset.prod_ne_zero_iff.mp p j (Finset.mem_univ j)
  let u := ∏ j ∈ Finset.univ.erase i, U j (a j) (b j)
  let v := ∏ j ∈ Finset.univ.erase i, V j (a j) (b j)
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hU j
  have hv : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  have prod_update (Q : ∀ i, Op (X i)) (x y : X i) :
      kron Q (Function.update a i x) (Function.update b i y) =
        (∏ j ∈ Finset.univ.erase i, Q j (a j) (b j)) * Q i x y := by
    change (∏ j, Q j (Function.update a i x j) (Function.update b i y j)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  refine ⟨c*v/u,div_ne_zero (mul_ne_zero hc hv) hu,Matrix.ext fun x y => ?_⟩
  have exy := congrArg (fun M : Op (Config X) => M (Function.update a i x) (Function.update b i y)) h
  change kron U _ _ = c * kron V _ _ at exy
  rw [prod_update,prod_update] at exy
  change u * U i x y = c * (v * V i x y) at exy
  change U i x y = (c*v/u) * V i x y
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hu).mpr
  rw [mul_comm (U i x y),exy,mul_assoc]

end Holant.Pauli.Change
