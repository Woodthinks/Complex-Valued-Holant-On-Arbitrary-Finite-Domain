import Holant.ManyBundlePower

/-! On an arbitrary directed cone, testing positive matrices is equivalent
to ordinary-topological rank persistence for two copies of each original
physical wire. The three ranks are the flattening ranks of the four-port
output. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Channel Pauli Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
open Interpolation (hull_closed tab)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {B : Cook.Directed.Bundle C} {S : Set (Gate B D)}

/-- The flattening across the two positions of the first copy, expressed
as a positive Gram matrix on those positions. -/
def wireGram (M : Channel.Op (D × D)) : Channel.Op (D × D) :=
  gateRealign M * (gateRealign M)ᴴ

omit [DecidableEq D] [Nonempty D] in
theorem wireGram_continuous : Continuous (wireGram (D := D)) := by
  have h : Continuous (gateRealign (X := D)) := by
    apply continuous_matrix
    intro a b
    exact continuous_id.matrix_elem _ _
  exact h.matrix_mul h.matrix_conjTranspose

/-- A passing physical cone forbids a drop in the joint rank when both
one-position ranks persist along a convergent sequence. -/
def WireRankStable (S : Set (Gate B D)) : Prop :=
  ∀ i : C × Bool, ∀ {M : ℕ → Channel.Op (D × D)} {N : Channel.Op (D × D)},
    Tendsto M atTop (𝓝 N) → trace (wireGram N) ≠ 0 →
    (∀ᶠ n in atTop, ((spot D i).pair (spot D i)).Allows S (M n)) →
    (∀ᶠ n in atTop, (left (wireGram (M n))).rank = (left (wireGram N)).rank) →
    (∀ᶠ n in atTop, (right (wireGram (M n))).rank = (right (wireGram N)).rank) →
    ∀ᶠ n in atTop, (wireGram (M n)).rank = (wireGram N).rank

private theorem wireGram_allows (H : Physical S) (i : C × Bool) {M : Channel.Op (D × D)}
    (hM : ((spot D i).pair (spot D i)).Allows S M) :
    ((spot D i).pair (spot D i).dual).Allows S (wireGram M) := by
  let P := spot D i
  let R := Six.Rules.given H.identity H.ports H.adjoint
  have h := R.density hM
  rw [Six.Rules.dual_pair] at h
  let middle := ((Six.Rules.assoc_order P.dual P P.dual).inverse.seq
    ((Six.Rules.swap_order P.dual P).parallel (Six.Rules.same_order P.dual))).seq
      (Six.Rules.assoc_order P P.dual P.dual)
  let order := ((Six.Rules.assoc_order P P.dual (P.pair P.dual)).seq
    ((Six.Rules.same_order P).parallel middle)).seq
      (Six.Rules.assoc_order P P (P.dual.pair P.dual)).inverse
  have he := R.trace (R.move order h)
  change (P.pair P.dual).Allows S _ at he
  convert he using 2
  ext a b
  rw [wireGram, Matrix.mul_apply]
  rfl

theorem wireRankStable_of_physical (H : Physical S) : WireRankStable S := by
  intro i M N ht hn hav hl hr
  have hm : ∀ᶠ n in atTop, Reader.Pass (wireGram (M n)) := hav.mono fun _ hn =>
    H.positive _ _ (wireGram_allows H i hn)
  exact joint_rank_of_reader ((wireGram_continuous.tendsto N).comp ht) hn
    (fun _ => Matrix.posSemidef_self_mul_conjTranspose _) hm hl hr

variable {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]

omit [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq Z] [Nonempty Z] in
private theorem continuous_bentGate (A : Matrix D Z ℂ) : Continuous (bentGate A) := by
  have hm : Continuous (fun T : Four Z => shuffle (diagramMatrix T)) :=
    continuous_matrix fun _ _ => continuous_apply _
  exact (continuous_const.matrix_mul hm).matrix_mul continuous_const

omit [DecidableEq D] [Nonempty D] [Nonempty Z] in
private theorem wireGram_bentGate {A : Matrix D Z ℂ} (ha : Aᴴ * A = 1) (T : Four Z) :
    wireGram (bentGate A T) = Channel.expand (paired A A) (diagramMatrix T * (diagramMatrix T)ᴴ) :=
  gateGram_expand A ha (diagramMatrix T)

omit [DecidableEq D] [Nonempty D] in
private theorem bentGate_marginal_rank {A : Matrix D Z ℂ} (ha : Aᴴ * A = 1) {T : Four Z}
    (ht : unitalTensor T) :
    (left (wireGram (bentGate A T))).rank = Fintype.card Z ∧
    (right (wireGram (bentGate A T))).rank = Fintype.card Z := by
  rw [wireGram_bentGate ha, paired, left_expand _ (Six.bar_isometry ha), Six.right_expand ha,
    rank_expand ha, rank_expand (Six.bar_isometry ha)]
  exact ⟨Matrix.rank_of_isUnit _ (gram_left_posDef ht).isUnit,
    Matrix.rank_of_isUnit _ (gram_right_posDef ht).isUnit⟩

variable {K L : Type} [Fintype K] [Fintype L] [DecidableEq L] {W : K → Matrix Z L ℂ}

omit [DecidableEq D] [Nonempty D] in
private theorem projection_of_wireRankStable (hs : WireRankStable S) (i : C × Bool)
    {A : Matrix D Z ℂ} (ha : Aᴴ * A = 1) (hW : Supported W)
    (hp : ∀ n : ℕ, 0 < n → ((spot D i).pair (spot D i)).Allows S
      (bentGate A (bend (linear W ^ n)))) :
    IsProjection W := by
  let T := bend (expectation hW)
  let M (n : ℕ) := bentGate A (bend (linear W ^ n))
  let N := bentGate A T
  have hT : unitalTensor T := bend_unital (expectation_one hW)
  have ht : Tendsto M atTop (𝓝 N) :=
    ((continuous_bentGate A).tendsto T).comp (power_bend_tendsto hW)
  have hn : trace (wireGram N) ≠ 0 := by
    rw [show N = bentGate A T from rfl, wireGram_bentGate ha,
      expand_trace (paired_isometry ha), ← right_trace]
    exact (gram_right_posDef hT).trace_pos.ne'
  have hav : ∀ᶠ n in atTop, ((spot D i).pair (spot D i)).Allows S (M n) :=
    (eventually_gt_atTop (0 : ℕ)).mono hp
  have hleft : ∀ᶠ n in atTop, (left (wireGram (M n))).rank = (left (wireGram N)).rank := by
    exact .of_forall fun n => (bentGate_marginal_rank ha (power_bend_unital hW n)).1.trans
      (bentGate_marginal_rank ha hT).1.symm
  have hright : ∀ᶠ n in atTop, (right (wireGram (M n))).rank = (right (wireGram N)).rank := by
    exact .of_forall fun n => (bentGate_marginal_rank ha (power_bend_unital hW n)).2.trans
      (bentGate_marginal_rank ha hT).2.symm
  obtain ⟨n,hm,hr⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hs i ht hn hav hleft hright)).exists
  change (wireGram (bentGate A _)).rank = (wireGram (bentGate A T)).rank at hr
  rw [wireGram_bentGate ha, wireGram_bentGate ha, rank_expand (paired_isometry ha),
    rank_expand (paired_isometry ha), Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_self_mul_conjTranspose] at hr
  exact (projection_iff_diagramMatrix_rank hW n hm).mpr hr

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype K] [Fintype L] [DecidableEq L] in
private theorem spot_of_wireRankStable (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ) (hs : WireRankStable S)
    (i : C × Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (Q : Placement C D Y)
    {M : Channel.Op (D × Y)} (hM : ((spot D i).pair Q).Allows S M) : Reader.Pass M := by
  intro hps hn
  have ht : 0 < trace M :=
    lt_of_le_of_ne hps.trace_nonneg (Ne.symm (mt hps.trace_eq_zero_iff.mp hn))
  let M' := (trace M)⁻¹ • M
  have hM' : ((spot D i).pair Q).Allows S M' := by
    change ((spot D i).pair Q).Allows S ((trace M)⁻¹ • M)
    rw [Placement.Allows, Placement.encode_smul]
    exact OpenCone.smul hM _
  have hM't : trace M' = 1 := by
    change trace ((trace M)⁻¹ • M) = 1
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  obtain ⟨V,hV⟩ := exists_choi (hps.smul (inv_nonneg.mpr ht.le))
  change choi V = M' at hV
  rw [← hV] at hM' hM't
  obtain ⟨m,n,A,U,V',c,hc⟩ := normalized_criterion V hM't
  have hWt : trace (choi V') = 1 := c.trace.trans hM't
  let : Nonempty (Fin m) := by
    by_contra! hn₀
    simp [Matrix.trace] at hWt
  let R := Six.Rules.given identity ports adjoint
  have hpow : R.powers := fun h hN t => allows_powers hN (powerAt_hull h t)
  have hP : IsProjection V' := projection_of_wireRankStable hs i c.first c.active (fun k hk => by
    rw [bentGate,diagramMatrix_bend]
    exact Six.Rules.ambient_power hpow c hM' k hk)
  refine ⟨(trace M)⁻¹, inv_ne_zero ht.ne', ?_⟩
  change Matched M'
  rw [← hV]
  exact hc.mpr hP

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype K] [Fintype L] [DecidableEq L] in
theorem physical_of_wireRankStable (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ) (hs : WireRankStable S) : Physical S := by
  refine ⟨identity,ports,adjoint,?_⟩
  intro X Y _ _ P Q M hM
  classical
  exact positive_of_spot identity ports adjoint
    (fun i _ _ Q => spot_of_wireRankStable identity ports adjoint hs i Q) P Q hM

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype K] [Fintype L] [DecidableEq L] in
theorem physical_iff_wireRankStable (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ) : Physical S ↔ WireRankStable S :=
  ⟨wireRankStable_of_physical, physical_of_wireRankStable identity ports adjoint⟩

end Holant.Many
