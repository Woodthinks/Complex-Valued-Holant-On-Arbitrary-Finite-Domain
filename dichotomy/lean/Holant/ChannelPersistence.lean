import Holant.ChannelGap
import Holant.SingularValue

/-!
# Rank persistence in the channel test

A fixed gap from zero, scaled by the trace, forces eventual equality of
ranks in a convergent sequence of positive matrices. Compactness is needed
only for the unitary diagonalizers. We apply the result to the last marginal
of the unital four-port tensors, and hence to the ranks of the channel powers.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Filter Topology Gauge

variable [DecidableEq X]

omit [DecidableEq X] in
theorem sand_rank_le (A R : Op X) : (sand A R).rank ≤ R.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem sand_rank (U : Rot X) (R : Op X) : (sand U.val R).rank = R.rank := by
  have he : sand U.valᴴ (sand U.val R) = R := by
    unfold sand
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      rot_left, Matrix.one_mul, Matrix.mul_assoc, rot_left, Matrix.mul_one]
  have hle := sand_rank_le U.valᴴ (sand U.val R)
  rw [he] at hle
  exact le_antisymm (sand_rank_le U.val R) hle

theorem diagonal_rank {U : Rot X} {R : Op X} {p : X → ℂ}
    (he : sand U.val R = diagonal p) :
    R.rank = Fintype.card {i // p i ≠ 0} := by
  classical
  rw [← sand_rank U, he, Matrix.rank_diagonal]

theorem sand_tendsto {A : ℕ → Op X} {B : Op X} {U : ℕ → Rot X} {V : Rot X}
    (hu : Tendsto U atTop (𝓝 V)) (ha : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => sand (U n).val (A n)) atTop (𝓝 (sand V.val B)) := by
  have hc : Continuous (fun p : Rot X × Op X => sand p.1.val p.2) :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
      (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose
  have hh := (hc.tendsto (V,B)).comp (hu.prodMk_nhds ha)
  simpa only [Function.comp_def] using hh

theorem diagonal_tendsto {A : ℕ → Op X} {B : Op X} {U : ℕ → Rot X} {V : Rot X}
    {p : ℕ → X → ℂ} (hu : Tendsto U atTop (𝓝 V)) (ha : Tendsto A atTop (𝓝 B))
    (hd : ∀ n, sand (U n).val (A n) = diagonal (p n)) :
    ∃ q, sand V.val B = diagonal q ∧ Tendsto p atTop (𝓝 q) := by
  let q := Matrix.diag (sand V.val B)
  have hc := sand_tendsto hu ha
  have hp : Tendsto p atTop (𝓝 q) := by
    simpa only [Function.comp_def, hd, Matrix.diag_diagonal] using
      (continuous_matrix_diag.tendsto _).comp hc
  refine ⟨q, tendsto_nhds_unique hc ?_, hp⟩
  simpa only [Function.comp_def, hd] using
    ((show Continuous (Matrix.diagonal : (X → ℂ) → Op X) from
      continuous_id.matrix_diagonal).tendsto _).comp hp

theorem gap_support {a b : ℕ → ℂ} {A B d : ℂ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hd : 0 < d)
    (hg : ∀ᶠ n in atTop, b n ≠ 0 → d ≤ a n * b n) :
    ∀ᶠ n in atTop, b n ≠ 0 ↔ B ≠ 0 := by
  by_cases hz : B = 0
  · have hh : Tendsto (fun n => (a n * b n).re) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hz, mul_zero, Complex.zero_re] using
        (Complex.continuous_re.tendsto _).comp (ha.mul hb)
    filter_upwards [hg, hh.eventually (gt_mem_nhds (Complex.pos_iff.mp hd).1)] with n hn hlt
    exact ⟨fun hb => (not_le.mpr hlt (Complex.le_def.mp (hn hb)).1).elim,
      fun h => (h hz).elim⟩
  filter_upwards [hb.eventually_ne hz] with n hn
  exact iff_of_true hn hz

/-- No continuously chosen eigenbasis is required. -/
theorem rank_persistence {A : ℕ → Op X} {B : Op X} (ha : Tendsto A atTop (𝓝 B))
    (hp : ∀ n, (A n).PosSemidef) {d : ℂ} (hd : 0 < d)
    (hg : ∀ᶠ n in atTop, ∀ (U : Rot X) (p : X → ℂ), sand U.val (A n) = diagonal p →
      ∀ i, p i ≠ 0 → d ≤ trace (A n) * p i) :
    ∀ᶠ n in atTop, (A n).rank = B.rank := by
  classical
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose U p hU using fun n => diagonalize (hp (φ n))
  let : FirstCountableTopology (Rot X) :=
    (show Topology.IsInducing (Y := X → X → ℂ) (fun a : Rot X => fun i j => a.val i j)
      from ⟨rfl⟩).firstCountableTopology
  let : CompactSpace (Rot X) := compact_rot
  obtain ⟨V, ψ, hψ, hu⟩ := CompactSpace.tendsto_subseq U
  have ht := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hc := ha.comp ht
  obtain ⟨q, hv, hq⟩ := diagonal_tendsto (p := p ∘ ψ) hu hc (fun n => hU (ψ n))
  have htr := (continuous_id.matrix_trace.tendsto _).comp hc
  have hs : ∀ᶠ n in atTop, ∀ i, p (ψ n) i ≠ 0 ↔ q i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply gap_support htr (tendsto_pi_nhds.mp hq i) hd
    filter_upwards [ht.eventually hg] with n h
    exact h (U (ψ n)) (p (ψ n)) (hU (ψ n)) i
  obtain ⟨n, hn⟩ := hs.exists
  apply hbad (ψ n)
  rw [diagonal_rank (hU (ψ n)), diagonal_rank hv]
  exact Fintype.card_congr (Equiv.subtypeEquivRight hn)

omit [DecidableEq X] in
theorem continuous_splitJoint : Continuous (splitJoint (X := X)) := by
  apply continuous_matrix
  intro i j
  simp only [splitJoint, choi, ofTensor, Marginal.split, Matrix.of_apply]
  exact continuous_finsetSum _ fun _ _ => (continuous_apply _).mul (continuous_apply _).star

omit [DecidableEq X] [Fintype Y] in
theorem continuous_right : Continuous (right (X := X) (Y := Y)) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _

theorem unital_rank_persistence [Nonempty X] {T : ℕ → Four X} {L : Four X}
    (ht : Tendsto T atTop (𝓝 L)) (hu : ∀ᶠ n in atTop, unitalTensor (T n))
    (hp : ∀ᶠ n in atTop, Marginal.Pass (Marginal.split (T n))) :
    ∀ᶠ n in atTop, (diagramMatrix (T n)).rank = (diagramMatrix L).rank := by
  have hc : Tendsto (fun n => right (splitJoint (T n))) atTop (𝓝 (right (splitJoint L))) :=
    ((continuous_right.comp continuous_splitJoint).tendsto _).comp ht
  have hd : 0 < (Fintype.card X : ℂ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [← splitJoint_rank]
  apply rank_persistence hc (fun n => right_pos (splitJoint_positive _)) (mul_pos hd hd)
  filter_upwards [hu, hp] with n h hn
  intro V p he i hi
  rw [right_trace]
  exact unital_gap h hn V p he i hi

variable [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem power_bend_unital (h : Supported V) (n : ℕ) :
    unitalTensor (bend (linear V ^ n)) := by
  apply bend_unital
  rw [linear_power, Function.iterate_fixed (S_one h)]

/-- The single-bundle inference in the four-port lemma. Only eventual passing
of the indicated split is needed. -/
theorem projection_of_power_test [Nonempty X] (h : Supported V)
    (hp : ∀ᶠ n in atTop, Marginal.Pass (Marginal.split (bend (linear V ^ n)))) :
    IsProjection V := by
  have he := unital_rank_persistence (power_bend_tendsto h)
    (Eventually.of_forall (power_bend_unital h)) hp
  obtain ⟨m, hm, hh⟩ := ((eventually_gt_atTop (0 : ℕ)).and he).exists
  exact (projection_iff_diagramMatrix_rank h m hm).mpr hh

/-- Non-idempotence gives reflected, balanced four-port violations at
arbitrarily large positive powers, without any choice of basis. -/
theorem failing_power [Nonempty X] (h : Supported V) (hf : ¬IsProjection V) (m : ℕ) :
    ∃ n > m, Directed.Reflected (bend (linear V ^ n)) ∧
      Directed.Balanced (bend (linear V ^ n)) ∧
      ¬Marginal.Pass (Marginal.split (bend (linear V ^ n))) := by
  have hn := mt (projection_of_power_test h) hf
  obtain ⟨n, hnm, hn⟩ := frequently_atTop'.mp (not_eventually.mp hn) m
  exact ⟨n, hnm, power_bend_reflected V n, power_bend_balanced V n, hn⟩

theorem eventual_failure [Nonempty X] (h : Supported V) (hf : ¬IsProjection V) :
    ∀ᶠ n in atTop, ¬Marginal.Pass (Marginal.split (bend (linear V ^ n))) := by
  by_contra hn
  have hfq : ∃ᶠ n in atTop, Marginal.Pass (Marginal.split (bend (linear V ^ n))) := hn
  obtain ⟨φ, hφ, hgood⟩ := extraction_of_frequently_atTop hfq
  have he := unital_rank_persistence ((power_bend_tendsto h).comp hφ.tendsto_atTop)
    (Eventually.of_forall fun n => power_bend_unital h (φ n)) (Eventually.of_forall hgood)
  obtain ⟨m, hm, hh⟩ := ((hφ.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℕ))).and he).exists
  exact hf ((projection_iff_diagramMatrix_rank h (φ m) hm).mpr hh)

end Holant.Channel