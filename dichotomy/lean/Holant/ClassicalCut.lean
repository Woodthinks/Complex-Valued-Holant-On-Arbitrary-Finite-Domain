import Holant.ClassicalRanks
import Holant.MatchedProjection

/-!
# The two terminal cuts

A single sector with a one-dimensional shared factor is a product.
A single sector with a one-dimensional left spectator communicates the
entire matrix algebra on the left support. The right marginal may be
singular throughout.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

namespace MatchedSpace

variable (M : Blocks X Y)

def map : Op Y →ₗ[ℂ] Op X where
  toFun := applyK M.kraus
  map_add' := applyK_add M.kraus
  map_smul' := applyK_smul M.kraus

theorem amp_ne (s : M.AB) : M.amplitude s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (M.p.coeff_ne_zero s.1)
    ((M.eta s.1).coeff_ne_zero s.2.1)) ((M.beta s.1).coeff_ne_zero s.2.2)

theorem hit (hn : Subsingleton (Fin M.n)) {i : Fin M.n} (hb : Subsingleton (M.B i))
    (a d : M.A i) (b : M.B i) :
    M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ ∈ LinearMap.range (map M) := by
  classical
  let x := M.amplitude ⟨i,a,b⟩ * M.amplitude ⟨i,d,b⟩
  have hx : x ≠ 0 := mul_ne_zero (amp_ne M _) (amp_ne M _)
  have he : map M (M.reverse.shared i a d) =
      x • M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ := by
    change applyK _ _ = _
    rw [M.original_formula,single_sum hn i]
    simp [M.read_same,ite_smul]
    rw [Blocks.shared,single_sum hb b,M.gamma_unit]
  refine ⟨x⁻¹ • M.reverse.shared i a d,?_⟩
  rw [map_smul,he,inv_smul_smul₀ hx]

theorem hit_unit (hn : Subsingleton (Fin M.n)) {i : Fin M.n} (hb : Subsingleton (M.B i))
    (s t : M.AB) : M.L.unit s t ∈ LinearMap.range (map M) := by
  obtain ⟨j,a,b⟩ := s
  obtain ⟨k,d,e⟩ := t
  obtain rfl : i = j := hn.elim _ _
  obtain rfl : i = k := hn.elim _ _
  obtain rfl : b = e := hb.elim _ _
  exact hit M hn hb a d b

theorem unit_spans [DecidableEq X] [DecidableEq I] (F : Frame X I) (V : Submodule ℂ (Op X))
    (h : ∀ i j, F.unit i j ∈ V) (hs : (∑ i, F.unit i i) = 1) (A : Op X) : A ∈ V := by
  have he : A = (∑ i, F.unit i i) * A * (∑ i, F.unit i i) := by
    rw [hs,Matrix.one_mul,Matrix.mul_one]
  rw [he,Matrix.sum_mul,Matrix.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  let c := (star (F.vec i) ᵥ* A) ⬝ᵥ F.vec j
  have hx : F.unit i i * A * F.unit j j = c • F.unit i j := by
    rw [Frame.unit,Frame.unit,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec]
    ext x y
    simp only [Frame.unit,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,c]
    ring
  rw [hx]
  exact V.smul_mem c (h i j)

theorem surjective (hn : Subsingleton (Fin M.n)) {i : Fin M.n} (hb : Subsingleton (M.B i))
    (hl : (left M.rho).PosDef) : Function.Surjective (contraction M.rho) := by
  classical
  have hs := block_sum M hl
  rw [single_sum hn i] at hs
  have ht (s : M.AB) : s.1 = i := hn.elim _ _
  simp only [block,Frame.diagonal,ht,↓reduceIte,one_smul] at hs
  intro A
  obtain ⟨B,hB⟩ := unit_spans M.L _ (hit_unit M hn hb) hs A
  exact ⟨B,(contraction_choi M.kraus _).trans hB⟩

end MatchedSpace

/-- Terminality at a specified left factor says that no sector
projection or proper shared matrix factor can refine that factor. -/
def Terminal (R : Op (X × Y)) : Prop :=
  ∃ M : Blocks X Y, M.rho = R ∧ Subsingleton (Fin M.n) ∧
    ∃ i, Subsingleton (M.A i) ∨ Subsingleton (M.B i)

namespace Terminal

open MatchedSpace

variable {R : Op (X × Y)}

theorem alternative (h : Terminal R) :
    (R.rank = (left R).rank * (right R).rank ∧ R = left R ⊗ₖ right R) ∨
    ((right R).rank = (left R).rank * R.rank ∧
      ((left R).PosDef → Function.Surjective (contraction R))) := by
  obtain ⟨M,rfl,hn,i,ha|hb⟩ := h
  · exact Or.inl ⟨product_rank M hn ha,product M hn ha⟩
  · exact Or.inr ⟨full_rank M hn hb,surjective M hn hb⟩

theorem ratio (h : Terminal R) :
    R.rank = (left R).rank * (right R).rank ∨
    (right R).rank = (left R).rank * R.rank :=
  h.alternative.imp And.left And.left

theorem positive (h : Terminal R) : 0 < (left R).rank := by
    obtain ⟨M,rfl,_⟩ := h
    obtain ⟨i⟩ := amplitude_nonempty M.p
    obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
    obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
    rw [left_rank]
    exact Fintype.card_pos_iff.mpr ⟨⟨i,a,b⟩⟩

theorem independent (h : Terminal R) (hr : (right R).rank < R.rank) :
    R = left R ⊗ₖ right R := by
  rcases h.alternative with hl|hh
  · exact hl.2
  have hp := h.positive
  exact (hr.not_ge ((Nat.le_mul_of_pos_left _ hp).trans_eq hh.1.symm)).elim

theorem dependent (h : Terminal R) (hr : R.rank < (right R).rank)
    (hl : (left R).PosDef) : Function.Surjective (contraction R) := by
  rcases h.alternative with hh|hh
  · have hp := h.positive
    exact (hr.not_ge ((Nat.le_mul_of_pos_left _ hp).trans_eq hh.1.symm)).elim
  exact hh.2 hl

end Terminal

end Holant.Pauli

