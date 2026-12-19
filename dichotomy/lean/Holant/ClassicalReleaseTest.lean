import Holant.ClassicalRelease

/-!
# Testing a nonzero control

Conditioning on one simultaneous value of a classical register is sound
for the positive matched-channel test. The retained control weight is
removed by taking the trace on the selected block.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A B X Y I : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  {E : I → Op A} {F : I → Op B} {R : I → Op (X × Y)}

omit [Fintype I] in
theorem Sectors.positive (h : Sectors E) (i : I) : (E i).PosSemidef := by
  have hq := Matrix.posSemidef_self_mul_conjTranspose (E i)
  rwa [h.adj,h.idem] at hq

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Y] in
theorem direct_smul (c : ℂ) :
    c • direct E F R = direct E F (fun i => c • R i) := by
  simp only [direct,Finset.smul_sum,splice,Matrix.kronecker_smul,Matrix.submatrix_smul]
  rfl

theorem direct_positive (hE : Sectors E) (hF : Sectors F) (hr : ∀ i, (R i).PosSemidef) :
    (direct E F R).PosSemidef := by
  classical
  apply Matrix.nonneg_iff_posSemidef.mp
  refine Finset.sum_nonneg fun i _ => ?_
  exact ((((hE.positive i).kronecker (hF.positive i)).kronecker (hr i)).submatrix
    (Mixing.weave A X B Y)).nonneg

theorem direct_trace :
    trace (direct E F R) = ∑ i, trace (E i) * trace (F i) * trace (R i) := by
  rw [direct,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.trace_kronecker,← Matrix.trace_kronecker]
  exact Fintype.sum_equiv (Mixing.weave A X B Y) _ _ fun _ => rfl

omit [Fintype I] in
theorem Sectors.strict (h : Sectors E) (i : I) : 0 < trace (E i) :=
  lt_of_le_of_ne (h.positive i).trace_nonneg (Ne.symm (mt (h.positive i).trace_eq_zero_iff.mp (h.live i)))

theorem pass (hE : Sectors E) (hF : Sectors F) (hr : ∀ i, (R i).PosSemidef)
    (test : Reader.Pass (direct E F R)) (i : I) : Reader.Pass (R i) := by
  classical
  intro hp hn
  have ht : 0 < trace (R i) :=
    lt_of_le_of_ne hp.trace_nonneg (Ne.symm (mt hp.trace_eq_zero_iff.mp hn))
  have hb : 0 < trace (direct E F R) := by
    rw [direct_trace]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_pos (hE.strict j) (hF.strict j)).le
      (hr j).trace_nonneg) ⟨i,Finset.mem_univ _,mul_pos (mul_pos (hE.strict i) (hF.strict i)) ht⟩
  have hz : direct E F R ≠ 0 := fun he => hb.ne' (by rw [he,Matrix.trace_zero])
  obtain ⟨c,_,M,hm⟩ := test (direct_positive hE hF hr) hz
  have he := congrArg trace hm
  rw [M.rho_trace,Matrix.trace_smul,smul_eq_mul] at he
  have hc : c = (trace (direct E F R))⁻¹ :=
    eq_inv_of_mul_eq_one_left he.symm
  have hq : 0 < c * trace (R i) := mul_pos (hc ▸ inv_pos.mpr hb) ht
  obtain ⟨hq',him⟩ := Complex.pos_iff.mp hq
  have ht' : trace ((trace (R i))⁻¹ • R i) = 1 := by
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  rw [direct_smul] at hm
  refine ⟨_,inv_ne_zero ht.ne',release hE hF ⟨M,hm⟩ i hq' ht' (hp.smul (inv_pos.mpr ht).le) ?_⟩
  change c • R i = (((c * trace (R i)).re : ℂ)) • (trace (R i))⁻¹ • R i
  rw [show ((c * trace (R i)).re : ℂ) = c * trace (R i) from Complex.ext rfl him,
    smul_smul,mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]

end Conditional

end Holant.Pauli

