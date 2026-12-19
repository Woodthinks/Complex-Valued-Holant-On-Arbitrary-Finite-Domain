import Holant.ChannelPersistence

/-! Rank persistence on the occupied part of the marginal. The two
individual ranks may be smaller than the ambient dimensions. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix Filter Topology Gauge
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The lower bound on the first marginal is needed only on its support. -/
theorem pass_bound_on_support {R : Op (X × Y)} (h : Passes R) (hR : R.PosSemidef)
    {p : X → ℂ} {q : Y → ℂ} (hl : left R = diagonal p) (hr : right R = diagonal q)
    {d e : ℂ} (hd : 0 ≤ d) (hgap : d • R ≤ R * R)
    (he : ∀ i, p i ≠ 0 → e ≤ p i) (j : Y) (hne : q j ≠ 0) : d * e ≤ trace R * q j := by
  obtain ⟨i, hi⟩ : ∃ i, R (i,j) (i,j) ≠ 0 := by
    by_contra! hc
    apply hne
    rw [← Matrix.diagonal_apply_eq q j, ← hr]
    simp [right, hc]
  have hdiag : 0 ≤ R (i,j) (i,j) := hR.diag_nonneg
  have hip : R (i,j) (i,j) ≤ p i := by
    rw [← Matrix.diagonal_apply_eq p i, ← hl]
    exact Finset.single_le_sum (f := fun k => R (i,k) (i,k))
      (fun _ _ => hR.diag_nonneg) (Finset.mem_univ j)
  have hpositive := lt_of_le_of_ne hdiag hi.symm
  have hdg : d * R (i,j) (i,j) ≤ (R * R) (i,j) (i,j) :=
    sub_nonneg.mp ((sub_nonneg.mpr hgap).posSemidef.diag_nonneg)
  have hpi : 0 ≤ p i := hdiag.trans hip
  apply le_of_mul_le_mul_right _ hpositive
  calc
    _ ≤ d * p i * R (i,j) (i,j) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he i (hpositive.trans_le hip).ne') hd) hdiag
    _ = p i * (d * R (i,j) (i,j)) := by ring
    _ ≤ p i * (R * R) (i,j) (i,j) := mul_le_mul_of_nonneg_left hdg hpi
    _ ≤ trace R * q j * R (i,j) (i,j) := pass_bound_at h hR hl hr i j hi

omit [DecidableEq X] in
private theorem support_stable_of_card {p : ℕ → X → ℂ} {q : X → ℂ}
    (hp : Tendsto p atTop (𝓝 q))
    (hc : ∀ᶠ n in atTop, (Finset.univ.filter fun i => p n i ≠ 0).card =
      (Finset.univ.filter fun i => q i ≠ 0).card) :
    ∀ᶠ n in atTop, ∀ i, p n i ≠ 0 ↔ q i ≠ 0 := by
  have hs : ∀ᶠ n in atTop, ∀ i, q i ≠ 0 → p n i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : q i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact (Tendsto.eventually_ne (tendsto_pi_nhds.mp hp i) hi).mono
        (fun _ hz _ => hz)
  filter_upwards [hc, hs] with n hcard hsub
  have he : (Finset.univ.filter fun i => q i ≠ 0) =
      (Finset.univ.filter fun i => p n i ≠ 0) := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) hcard.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub i (Finset.mem_filter.mp hi).2⟩
  intro i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    Iff.of_eq (congrArg (fun s : Finset X => i ∈ s) he.symm)

theorem positive_diagonal [Nonempty X] {A : ℕ → Op X} {B : Op X}
    (ha : Tendsto A atTop (𝓝 B)) (hp : ∀ n, (A n).PosSemidef)
    (hr : ∀ᶠ n in atTop, (A n).rank = B.rank) :
    ∃ (φ : ℕ → ℕ) (d : ℂ), StrictMono φ ∧ 0 < d ∧
      ∀ᶠ n in atTop, ∃ (U : Rot X) (p : X → ℂ), sand U.val (A (φ n)) = diagonal p ∧
        ∀ i, p i ≠ 0 → d ≤ p i := by
  choose U p hU using fun n => diagonalize (hp n)
  let : FirstCountableTopology (Rot X) :=
    (show Topology.IsInducing (Y := X → X → ℂ) (fun a : Rot X => fun i j => a.val i j)
      from ⟨rfl⟩).firstCountableTopology
  let : CompactSpace (Rot X) := compact_rot
  obtain ⟨V, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq U
  obtain ⟨q, hq, hp'⟩ := diagonal_tendsto (p := p ∘ φ) hu
    (ha.comp hφ.tendsto_atTop) (fun k => hU (φ k))
  have hstable := support_stable_of_card hp' ((hφ.tendsto_atTop.eventually hr).mono
    (fun n hn => by
      rw [diagonal_rank (hU (φ n)), diagonal_rank hq] at hn
      simpa only [Fintype.card_subtype, Function.comp_apply] using hn))
  have hb : B.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto ha
    (Eventually.of_forall hp)
  have hq0 : ∀ i, 0 ≤ q i := Matrix.posSemidef_diagonal_iff.mp
    (hq ▸ hb.mul_mul_conjTranspose_same V.val)
  let floor (i : X) : ℝ := if q i = 0 then 1 else (q i).re / 2
  have hqPos (i : X) (hi : q i ≠ 0) : 0 < (q i).re :=
    (Complex.pos_iff.mp (lt_of_le_of_ne (hq0 i) hi.symm)).1
  have hf (i : X) : 0 < floor i := by
    by_cases h : q i = 0
    · simp [floor, h]
    simpa only [floor, ite_eq_right h] using half_pos (hqPos i h)
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ floor Finset.univ_nonempty
  refine ⟨φ, (floor i : ℂ), hφ, Complex.pos_iff.mpr ⟨hf i, rfl⟩, ?_⟩
  have hlarge : ∀ᶠ n in atTop, ∀ j, q j ≠ 0 → floor i < (p (φ n) j).re := by
    apply eventually_all.mpr
    intro j
    by_cases h : q j = 0
    · exact Eventually.of_forall fun _ hz => (hz h).elim
    have hlt : floor i < (q j).re := (hi j (Finset.mem_univ _)).trans_lt
      (by simpa only [floor, ite_eq_right h] using half_lt_self (hqPos j h))
    have ht := (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp hp' j)
    exact (ht.eventually (lt_mem_nhds hlt)).mono (fun _ ht' _ => ht')
  filter_upwards [hstable, hlarge] with n hs hn
  refine ⟨U (φ n), p (φ n), hU (φ n), fun j hj => Complex.le_def.mpr ⟨?_, ?_⟩⟩
  · exact (hn j ((hs j).mp hj)).le
  · have h0 := (hp (φ n)).mul_mul_conjTranspose_same (U (φ n)).val
    change (sand _ _).PosSemidef at h0
    rw [hU] at h0
    simpa using (Complex.nonneg_iff.mp (Matrix.posSemidef_diagonal_iff.mp h0 j)).2

theorem diagonal_square_gap {A : Op X} (hA : A.PosSemidef)
    {U : Rot X} {p : X → ℂ} (hU : sand U.val A = diagonal p) {d : ℂ}
    (hp : ∀ i, p i ≠ 0 → d ≤ p i) : d • A ≤ A * A := by
  have hn : ∀ i, 0 ≤ p i := Matrix.posSemidef_diagonal_iff.mp
    (hU ▸ hA.mul_mul_conjTranspose_same U.val)
  have hd : d • sand U.val A ≤ sand U.val (A * A) := by
    rw [sand_mul, hU, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    apply sub_nonneg.mp
    rw [Matrix.diagonal_sub]
    apply (Matrix.PosSemidef.diagonal fun i => ?_).nonneg
    change 0 ≤ p i * p i - d * p i
    by_cases hi : p i = 0
    · simp [hi]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hp i hi) (hn i))
  rw [← sand_scale] at hd
  have h_inv (M : Op X) : sand U.valᴴ (sand U.val M) = M := by
    unfold sand
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      rot_left, Matrix.one_mul, Matrix.mul_assoc, rot_left, Matrix.mul_one]
  simpa only [h_inv] using sand_mono U.valᴴ hd

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem continuous_left : Continuous (left (X := X) (Y := Y)) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _

/-- A passing sequence with both single-bundle ranks fixed at the limit
cannot lose rank on the complementary bundle. -/
theorem right_rank_stratum [Nonempty X] [Nonempty Y] {A : ℕ → Op (X × Y)}
    {B : Op (X × Y)} (ha : Tendsto A atTop (𝓝 B)) (hp : ∀ n, (A n).PosSemidef)
    (ht : ∀ᶠ n in atTop, Passes (A n))
    (h₁ : ∀ᶠ n in atTop, (A n).rank = B.rank)
    (h₂ : ∀ᶠ n in atTop, (left (A n)).rank = (left B).rank) :
    ∀ᶠ n in atTop, (right (A n)).rank = (right B).rank := by
  by_contra hbad
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨φ, d, hφ, hd, hg⟩ := positive_diagonal (ha.comp hψ.tendsto_atTop)
    (fun n => hp (ψ n)) (hψ.tendsto_atTop.eventually h₁)
  let g := ψ ∘ φ
  have hgTop : Tendsto g atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  obtain ⟨τ, e, hτ, he, hf⟩ := positive_diagonal
    (((continuous_left.tendsto _).comp ha).comp hgTop)
    (fun n => left_pos (hp (g n))) (hgTop.eventually h₂)
  let f := g ∘ τ
  have hfTop : Tendsto f atTop atTop := hgTop.comp hτ.tendsto_atTop
  have hright := ((continuous_right.tendsto _).comp ha).comp hfTop
  have hr : ∀ᶠ n in atTop, (right (A (f n))).rank = (right B).rank := by
    apply rank_persistence hright (fun n => right_pos (hp (f n))) (mul_pos hd he)
    filter_upwards [hf, hτ.tendsto_atTop.eventually hg, hfTop.eventually ht]
      with n hleft hjoint hpass
    obtain ⟨U, p, hU, hdp⟩ := hleft
    obtain ⟨W, a, hW, hdq⟩ := hjoint
    intro V q hV i hi
    let R := A (f n)
    have hR := hp (f n)
    have he' : d • R ≤ R * R := diagonal_square_gap hR hW hdq
    have hg' := sand_mono (pairRot U V).val he'
    rw [sand_scale, sand_mul] at hg'
    change d * e ≤ trace (right R) * q i
    rw [right_trace, ← trace_sand (pairRot U V) R]
    exact pass_bound_on_support (passes_sand hpass U V)
      (hR.mul_mul_conjTranspose_same (pairRot U V).val)
      ((left_sand U V R).trans hU) ((right_sand U V R).trans hV) hd.le hg' hdp i hi
  obtain ⟨n, hn⟩ := hr.exists
  exact hbad (φ (τ n)) hn

omit [Fintype Y] [DecidableEq Y] in
/-- In the ordinary topology a fixed joint rank cannot decrease along
a passing four-port stratum with stable ranks on its first two ports. -/
theorem four_port_rank_of_mem_closure [Nonempty X] {S : Set (Four X)} {T : Four X}
    (hT : T ∈ closure S)
    (hpass : ∀ U ∈ S, Marginal.Pass (Marginal.split U))
    (h₁ : ∀ U ∈ S, (splitJoint U).rank = (splitJoint T).rank)
    (h₂ : ∀ U ∈ S, (left (splitJoint U)).rank = (left (splitJoint T)).rank)
    {r : ℕ} (h₃ : ∀ U ∈ S, (diagramMatrix U).rank = r) : (diagramMatrix T).rank = r := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hT
  have hrank := right_rank_stratum ((continuous_splitJoint.tendsto T).comp ht)
    (fun n => splitJoint_positive (u n))
    (Eventually.of_forall fun n => (passes_choi_iff _).mpr (hpass _ (hu n)))
    (Eventually.of_forall fun n => h₁ _ (hu n))
    (Eventually.of_forall fun n => h₂ _ (hu n))
  obtain ⟨n, hn⟩ := hrank.exists
  have he : (right (splitJoint (u n))).rank = (right (splitJoint T)).rank := hn
  rw [splitJoint_rank, splitJoint_rank] at he
  exact he.symm.trans (h₃ _ (hu n))

private theorem full_rank_of_left_inverse {Z : Type} [Fintype Z]
    {A : Matrix Z X ℂ} {L : Matrix X Z ℂ} (h : L * A = 1) : A.rank = Fintype.card X := by
  apply (Matrix.rank_le_card_width A).antisymm
  have hr := Matrix.rank_mul_le_right L A
  rwa [h, Matrix.rank_one] at hr

omit [Fintype Y] [DecidableEq Y] in
/-- Contracting the last pair of a unital four-port tensor gives a
left inverse for each of its first two single-port flattenings. -/
theorem unital_first_ranks {T : Four X} (h : unitalTensor T) :
    (splitJoint T).rank = Fintype.card X ∧ (left (splitJoint T)).rank = Fintype.card X := by
  have hflat : closePair X * flatten (Marginal.split T) = 1 := by
    ext i j
    rw [closePair_mul, Matrix.one_apply]
    simpa only [flatten, Matrix.of_apply, Marginal.split, eq_comm] using h j i
  have hcomp : closePair X * companion (Marginal.split T) = 1 := by
    ext i j
    rw [closePair_mul, Matrix.one_apply]
    simp only [companion, Matrix.of_apply, Marginal.split, ← star_sum, h i j, apply_ite star,
      star_one, star_zero]
  constructor
  · rw [splitJoint, choi_flatten, Matrix.rank_self_mul_conjTranspose]
    exact full_rank_of_left_inverse hflat
  · rw [splitJoint, left_companion, Matrix.rank_conjTranspose_mul_self]
    exact full_rank_of_left_inverse hcomp

variable {K : Type} [Fintype K] {V : K → Matrix X Y ℂ}

/-- A nonprojective supported channel gives a strict joint-rank loss
at the limit of its positive powers while both single-port ranks stay fixed. -/
theorem nonprojection_rank_loss (h : Supported V) (hnot : ¬IsProjection V) {n : ℕ} (hn : 0 < n) :
    (splitJoint (bend (linear V ^ n))).rank = (splitJoint (bend (expectation h))).rank ∧
    (left (splitJoint (bend (linear V ^ n)))).rank =
      (left (splitJoint (bend (expectation h)))).rank ∧
    (diagramMatrix (bend (expectation h))).rank < (diagramMatrix (bend (linear V ^ n))).rank := by
  have h₁ := unital_first_ranks (power_bend_unital h n)
  have h₂ := unital_first_ranks (bend_unital (expectation_one h))
  refine ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm, ?_⟩
  rw [diagramMatrix_bend, diagramMatrix_bend,
    matrixAt_rank pack (coordinates h.target), matrixAt_rank pack (coordinates h.target),
    linear_power_model h n, expectation_model h]
  refine lt_of_le_of_ne ?_ (fun he => hnot ((projection_iff_rank h n hn).mpr he.symm))
  rw [limit_rank h, power_rank h n hn]
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun i hi => by simp [hi]

end Holant.Channel
