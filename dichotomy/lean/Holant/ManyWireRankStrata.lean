import Holant.ManyWireRankCriterion
import Holant.FourPortRankCriterion

/-! The sequential physical rank criterion is the disjointness of the exact
four-port rank strata and their ordinary closures. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Channel Pauli Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
open Interpolation

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {B : Cook.Directed.Bundle C} {S : Set (Gate B D)}

/-- Read a logical matrix with alternating positions on the two copies
of its physical wire. -/
def fourOfGate : Channel.Op (D × D) ≃ Four D where
  toFun M t := M (t (false,false),t (true,false)) (t (false,true),t (true,true))
  invFun T := shuffle (diagramMatrix T)
  left_inv M := rfl
  right_inv T := by
    funext t
    change T (Cover.args (t (false,false)) (t (false,true)) (t (true,false)) (t (true,true))) = T t
    congr 1
    funext p
    rcases p with ⟨_|_,_|_⟩ <;> rfl

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem fourOfGate_continuous : Continuous (fourOfGate (D := D)) := by
  apply continuous_pi
  intro t
  exact continuous_id.matrix_elem _ _

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem fourOfGate_symm_continuous : Continuous (fourOfGate (D := D)).symm :=
  continuous_matrix fun _ _ => continuous_apply _

omit [DecidableEq D] [Nonempty D] in
theorem fourOfGate_ranks (M : Channel.Op (D × D)) :
    fourPortRanks (fourOfGate M) =
      ((left (wireGram M)).rank, (right (wireGram M)).rank, (wireGram M).rank) := by
  have he : wireGram M = diagramMatrix (fourOfGate M) * (diagramMatrix (fourOfGate M))ᴴ :=
    gateGram_unshuffle M
  unfold fourPortRanks
  rw [he, gram_left, gram_right, Matrix.rank_transpose, Matrix.rank_conjTranspose_mul_self,
    Matrix.rank_self_mul_conjTranspose, splitJoint, choi_flatten, Matrix.rank_self_mul_conjTranspose]

def singleWireOutputs (S : Set (Gate B D)) (i : C × Bool) : Set (Four D) :=
  fourOfGate '' {M | ((spot D i).pair (spot D i)).Allows S M}

omit [DecidableEq D] [Nonempty D] in
theorem singleWireOutputs_closed (S : Set (Gate B D)) (i : C × Bool) :
    IsClosed (singleWireOutputs S i) := by
  let P := (spot D i).pair (spot D i)
  have he : singleWireOutputs S i = {T | P.Allows S (fourOfGate.symm T)} := by
    ext T
    constructor
    · rintro ⟨M,hM,rfl⟩
      change P.Allows S M at hM
      change P.Allows S (fourOfGate.symm (fourOfGate M))
      rwa [Equiv.symm_apply_apply]
    · intro hT
      exact ⟨fourOfGate.symm T,hT,Equiv.apply_symm_apply _ _⟩
  rw [he]
  let t := fun T : Four D => tab (P.encode (fourOfGate.symm T))
  have hc : Continuous t := continuous_pi fun _ => continuous_apply _
  exact (hull_closed _).preimage hc

/-- An exact rank stratum cannot approach a lower joint rank with the two
single-position ranks fixed. -/
def NoEuclideanWireRankLoss (S : Set (Gate B D)) : Prop :=
  ∀ (i : C × Bool) (a b r s : ℕ), s < r →
    Disjoint (closure (fourPortStratum (singleWireOutputs S i) (a,b,r)))
      (fourPortStratum (singleWireOutputs S i) (a,b,s))

private theorem eq_zero_of_rank_zero {X : Type} [Fintype X] (A : Channel.Op X) (hr : A.rank = 0) :
    A = 0 := by
  classical
  have hz : A.mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.mp hr
  ext i j
  have he := LinearMap.mem_range_self A.mulVecLin (Pi.single j 1)
  rw [hz, Submodule.mem_bot] at he
  change A *ᵥ Pi.single j 1 = 0 at he
  have h := congrFun he i
  rwa [Matrix.mulVec_single_one, Matrix.col_apply] at h

omit [DecidableEq D] [Nonempty D] in
theorem noEuclideanWireRankLoss_of_stable (H : WireRankStable S) : NoEuclideanWireRankLoss S := by
  intro i a b r s hsr
  refine Set.disjoint_left.mpr ?_
  intro T hT ⟨_,hrT⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hT
  let M := fourOfGate.symm ∘ u
  let N := fourOfGate.symm T
  have hlim : Tendsto M atTop (𝓝 N) := (fourOfGate_symm_continuous.tendsto T).comp ht
  have hav (n : ℕ) : ((spot D i).pair (spot D i)).Allows S (M n) := by
    obtain ⟨G,hG,h⟩ := (hu n).1
    change ((spot D i).pair (spot D i)).Allows S G at hG
    change ((spot D i).pair (spot D i)).Allows S (fourOfGate.symm (u n))
    simpa only [← h, Equiv.symm_apply_apply] using hG
  have hR (n : ℕ) :
      ((left (wireGram (M n))).rank, (right (wireGram (M n))).rank, (wireGram (M n)).rank) = (a,b,r) := by
    have he := (hu n).2
    rwa [← Equiv.apply_symm_apply fourOfGate (u n), fourOfGate_ranks] at he
  have hN : ((left (wireGram N)).rank, (right (wireGram N)).rank, (wireGram N).rank) = (a,b,s) := by
    rwa [← Equiv.apply_symm_apply fourOfGate T, fourOfGate_ranks] at hrT
  have hL (n : ℕ) : (left (wireGram (M n))).rank = (left (wireGram N)).rank :=
    (congrArg Prod.fst (hR n)).trans (congrArg Prod.fst hN).symm
  have hright (n : ℕ) : (right (wireGram (M n))).rank = (right (wireGram N)).rank :=
    (congrArg (fun p => p.2.1) (hR n)).trans (congrArg (fun p => p.2.1) hN).symm
  have htrace : trace (wireGram N) ≠ 0 := by
    intro hz
    have hpos (G : Channel.Op (D × D)) : (wireGram G).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose _
    have hzero := (hpos N).trace_eq_zero_iff.mp hz
    have hleft0 : left (wireGram N) = 0 := by rw [hzero]; ext; simp [left]
    have hn : (left (wireGram (M 0))).rank = 0 := by rw [hL, hleft0, Matrix.rank_zero]
    have ht0 : trace (wireGram (M 0)) = 0 := by
      rw [← left_trace, eq_zero_of_rank_zero _ hn, Matrix.trace_zero]
    have hzero' := (hpos (M 0)).trace_eq_zero_iff.mp ht0
    have hrr := congrArg (fun p => p.2.2) (hR 0)
    rw [hzero', Matrix.rank_zero] at hrr
    change 0 = r at hrr
    omega
  obtain ⟨n,hn⟩ := (H i hlim htrace (.of_forall hav) (.of_forall hL) (.of_forall hright)).exists
  have hr := congrArg (fun p => p.2.2) (hR n)
  have hs := congrArg (fun p => p.2.2) hN
  exact hsr.ne ((hs.symm.trans hn.symm).trans hr)

omit [Nonempty D] in
theorem wireRankStable_of_noEuclideanWireRankLoss (H : NoEuclideanWireRankLoss S) :
    WireRankStable S := by
  intro i M N ht _ hav hl hr
  let a := (left (wireGram N)).rank
  let b := (right (wireGram N)).rank
  let s := (wireGram N).rank
  by_contra hfail
  have hge := rank_eventually_ge ((wireGram_continuous.tendsto N).comp ht)
  have hf : ∃ r ∈ Finset.range (Fintype.card (D × D) + 1), ∃ᶠ n in atTop,
      ((spot D i).pair (spot D i)).Allows S (M n) ∧
      (left (wireGram (M n))).rank = a ∧ (right (wireGram (M n))).rank = b ∧
      (wireGram (M n)).rank = r ∧ s < r := by
    apply (Finset.frequently_exists _).mp
    apply ((not_eventually.mp hfail).and_eventually (hav.and (hl.and (hr.and hge)))).mono
    rintro n ⟨hn,hM,hL,hR,hge'⟩
    refine ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (Matrix.rank_le_card_width _)),
      hM,hL,hR,rfl,lt_of_le_of_ne hge' (fun e => hn e.symm)⟩
  obtain ⟨r,_,hfreq⟩ := hf
  have hConv : Tendsto (fourOfGate ∘ M) atTop (𝓝 (fourOfGate N)) :=
    (fourOfGate_continuous.tendsto N).comp ht
  have hmem : ∀ᶠ n in atTop, fourOfGate (M n) ∈ singleWireOutputs S i :=
    hav.mono fun n hn => ⟨M n,hn,rfl⟩
  have hN := (singleWireOutputs_closed S i).mem_of_tendsto hConv hmem
  have hpre : ∃ᶠ n in atTop, fourOfGate (M n) ∈ fourPortStratum (singleWireOutputs S i) (a,b,r) := by
    apply hfreq.mono
    rintro n ⟨hM,hL,hR,hJ,_⟩
    exact ⟨⟨M n,hM,rfl⟩,by rw [fourOfGate_ranks,hL,hR,hJ]⟩
  obtain ⟨φ,hφ,hφn⟩ := extraction_of_frequently_atTop hpre
  have hc : fourOfGate N ∈ closure (fourPortStratum (singleWireOutputs S i) (a,b,r)) :=
    isClosed_closure.mem_of_tendsto (hConv.comp hφ.tendsto_atTop) (.of_forall fun n => subset_closure (hφn n))
  obtain ⟨_,_,_,_,_,hstrict⟩ := hfreq.exists
  exact Set.disjoint_left.mp (H i a b r s hstrict) hc ⟨hN, fourOfGate_ranks N⟩

theorem physical_iff_noEuclideanWireRankLoss
    (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ) : Physical S ↔ NoEuclideanWireRankLoss S :=
  (physical_iff_wireRankStable identity ports adjoint).trans
    ⟨noEuclideanWireRankLoss_of_stable, wireRankStable_of_noEuclideanWireRankLoss⟩

theorem physical_of_noFourPortRankLoss
    (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ)
    (h : ∀ i, NoFourPortRankLoss (singleWireOutputs S i)) : Physical S := by
  apply (physical_iff_noEuclideanWireRankLoss identity ports adjoint).mpr
  intro i a b r s hrs
  exact (h i a b r s hrs).mono_left (closure_minimal (subset_hull _) (hull_closed _))

theorem physical_iff_noFourPortRankLoss
    (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ)
    (comparison : ∀ i : C × Bool, ∀ r : ℕ × ℕ × ℕ,
      closure (fourPortStratum (singleWireOutputs S i) r) =
        hull (fourPortStratum (singleWireOutputs S i) r)) :
    Physical S ↔ ∀ i, NoFourPortRankLoss (singleWireOutputs S i) := by
  rw [physical_iff_noEuclideanWireRankLoss identity ports adjoint]
  unfold NoEuclideanWireRankLoss NoFourPortRankLoss
  simp only [comparison]

end Holant.Many
