import Holant.RankStratum
import Holant.ChannelPersistence
import Holant.ChannelInteraction
import Holant.SixFloor

/-! If the supports of a convergent family of matrices are contained in the
support of its limit, their ranks eventually equal its rank. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix Filter Topology Interpolation
open scoped ComplexOrder MatrixOrder

variable {X N : Type} [Fintype X] [DecidableEq X]

theorem isClosed_rank_le (n : ℕ) : IsClosed {A : Op X | A.rank ≤ n} := by
  let f : Op X → X × X → ℂ := fun A p => A p.1 p.2
  let g : (X × X → ℂ) → Op X := fun x => Matrix.of fun i j => x (i,j)
  have hf : Continuous f := continuous_pi fun p => continuous_id.matrix_elem p.1 p.2
  have hg : ∀ i j, Regular (fun x => g x i j) := fun i j => Regular.var (i,j)
  have hs := hull_closed {x | (g x).rank ≤ n}
  rw [rank_sublevel_hull hg n] at hs
  change IsClosed (f ⁻¹' {x | (g x).rank ≤ n})
  exact hs.preimage hf

theorem rank_eventually_ge {l : Filter N} {A : N → Op X} {B : Op X}
    (h : Tendsto A l (𝓝 B)) : ∀ᶠ n in l, B.rank ≤ (A n).rank := by
  by_cases he : B.rank = 0
  · exact .of_forall fun n => he ▸ Nat.zero_le _
  have him : B ∈ {M : Op X | M.rank ≤ B.rank - 1}ᶜ := by
    change ¬B.rank ≤ B.rank - 1
    omega
  have hn := ((isClosed_rank_le (X := X) (B.rank - 1)).isOpen_compl.mem_nhds him)
  filter_upwards [h.eventually hn] with n hA
  change ¬(A n).rank ≤ B.rank - 1 at hA
  omega

private theorem rank_mulVecLin (A : Op X) : A.rank = Module.finrank ℂ A.mulVecLin.range := by
  rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℂ X) (Pi.basisFun ℂ X),
    Matrix.toLin_eq_toLin']
  rfl

theorem rank_eventually_of_range {l : Filter N} {A : N → Op X} {B : Op X}
    (h : Tendsto A l (𝓝 B)) (hs : ∀ᶠ n in l,
      LinearMap.range (A n).mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∀ᶠ n in l, (A n).rank = B.rank := by
  filter_upwards [hs, rank_eventually_ge h] with n hsub hn
  apply le_antisymm _ hn
  rw [rank_mulVecLin,rank_mulVecLin]
  exact Submodule.finrank_mono hsub

theorem rank_mono_psd {A B : Op X} (hA : A.PosSemidef) (hle : A ≤ B) : A.rank ≤ B.rank := by
  have hk : B.mulVecLin.ker ≤ A.mulVecLin.ker := by
    intro x hx
    have hx' : B *ᵥ x = 0 := hx
    change A *ᵥ x = 0
    apply hA.dotProduct_mulVec_zero_iff.mp
    apply le_antisymm _ (hA.dotProduct_mulVec_nonneg x)
    have hz := (sub_nonneg.mpr hle).posSemidef.dotProduct_mulVec_nonneg x
    rwa [Matrix.sub_mulVec,hx',dotProduct_sub,dotProduct_zero,zero_sub,neg_nonneg] at hz
  rw [rank_mulVecLin,rank_mulVecLin]
  have hs := Submodule.finrank_mono hk
  have hl := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  omega

private theorem rank_smul_le (a : ℂ) (B : Op X) : (a • B).rank ≤ B.rank := by
  rw [rank_mulVecLin,rank_mulVecLin]
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨a • x,?_⟩
  exact (map_smul B.mulVecLin a x).trans (Matrix.smul_mulVec a B x).symm

/-- The marginal rank is eventually constant when the joint matrices are
dominated by scalar multiples of their limit. -/
theorem left_rank_eventually_of_domination {Y : Type} [Fintype Y]
    {l : Filter N} {A : N → Op (X × Y)} {B : Op (X × Y)}
    (h : Tendsto A l (𝓝 B)) (hA : ∀ n, (A n).PosSemidef)
    (hs : ∀ᶠ n in l, ∃ a : ℂ, A n ≤ a • B) :
    ∀ᶠ n in l, (left (A n)).rank = (left B).rank := by
  have hc : Continuous (left (X := X) (Y := Y)) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _
  filter_upwards [hs,rank_eventually_ge ((hc.tendsto B).comp h)] with n hdom hge
  obtain ⟨a,ha⟩ := hdom
  have hle : left (A n) ≤ a • left B := by
    apply sub_nonneg.mp
    rw [← left_smul, ← Mixing.left_sub]
    exact (left_pos (sub_nonneg.mpr ha).posSemidef).nonneg
  exact le_antisymm ((rank_mono_psd (left_pos (hA n)) hle).trans (rank_smul_le a _)) hge

private theorem psd_le_trace_smul_one {A : Op X} (ha : A.PosSemidef) :
    A ≤ trace A • (1 : Op X) := by
  obtain ⟨U,p,hU⟩ := diagonalize ha
  have hp (i : X) : 0 ≤ p i :=
    Matrix.posSemidef_diagonal_iff.mp (hU ▸ ha.mul_mul_conjTranspose_same U.val) i
  have ht : ∑ i, p i = trace A := by
    rw [← Matrix.trace_diagonal, ← hU, trace_sand]
  have hbound (i : X) : p i ≤ trace A := by
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hUn : sand U.val (-A) = diagonal (-p) := by
    rw [sand,Matrix.mul_neg,Matrix.neg_mul, ← sand, hU, Matrix.diagonal_neg]
    rfl
  have h := Six.sand_floor U hUn (fun i => neg_le_neg (hbound i))
  simpa only [neg_smul, neg_le_neg_iff] using h

private theorem posDef_exists_floor [Nonempty X] {B : Op X} (hB : B.PosDef) :
    ∃ d : ℂ, 0 < d ∧ d • (1 : Op X) ≤ B := by
  let U : Gauge.Rot X := star hB.isHermitian.eigenvectorUnitary
  let p i : ℂ := hB.isHermitian.eigenvalues i
  have hU : sand U.val B = diagonal p := by
    have he := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (hB.isHermitian.eigenvalues) Finset.univ_nonempty
  refine ⟨p i, Complex.pos_iff.mpr ⟨hB.eigenvalues_pos i,rfl⟩, Six.sand_floor U hU fun j => ?_⟩
  exact Complex.le_def.mpr ⟨hi j (Finset.mem_univ j),rfl⟩

/-- On a fixed support, a positive definite limit in compressed coordinates
dominates every positive form on that support, up to a scalar. -/
theorem expand_dominated [Nonempty X] {Y : Type} [Fintype Y] (E : Matrix Y X ℂ)
    {A B : Op X} (hA : A.PosSemidef) (hB : B.PosDef) :
    ∃ a : ℂ, E * A * Eᴴ ≤ a • (E * B * Eᴴ) := by
  obtain ⟨d,hd,hfloor⟩ := posDef_exists_floor hB
  let a := trace A / d
  have ha : 0 ≤ a := div_nonneg hA.trace_nonneg hd.le
  have hs := (sub_nonneg.mpr hfloor).posSemidef.smul ha
  have ham : a * d = trace A := div_mul_cancel₀ _ hd.ne'
  rw [smul_sub,smul_smul,ham] at hs
  have hle : A ≤ a • B := (psd_le_trace_smul_one hA).trans (sub_nonneg.mp hs.nonneg)
  have h := (sub_nonneg.mpr hle).posSemidef.mul_mul_conjTranspose_same E
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at h
  exact ⟨a,sub_nonneg.mp h.nonneg⟩

end Holant.Channel
