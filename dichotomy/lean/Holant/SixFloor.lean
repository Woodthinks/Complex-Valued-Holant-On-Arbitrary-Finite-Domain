import Holant.ChannelPersistence

/-! Positive definiteness at the limit bounds the positive forms below
along a subsequence. This is sufficient for every sequential obstruction. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Gauge Matrix Filter Topology Finset
open scoped Classical MatrixOrder ComplexOrder
variable {X : Type} [Fintype X] [DecidableEq X]

theorem sand_floor {M : Op X} (U : Rot X) {p : X → ℂ} (he : sand U.val M = diagonal p)
    {d : ℂ} (hd : ∀ i, d ≤ p i) : d • (1 : Op X) ≤ M := by
  have hx : d • (1 : Op X) ≤ sand U.val M := by
    rw [he,← Matrix.diagonal_one',← Matrix.diagonal_smul]
    exact sub_nonneg.mp (by rw [Matrix.diagonal_sub]; exact
      (Matrix.PosSemidef.diagonal (fun i => by simpa using sub_nonneg.mpr (hd i))).nonneg)
  have hh := sand_mono U.valᴴ hx
  simpa only [sand,conjTranspose_conjTranspose,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,rot_left,Matrix.one_mul] using
    (show sand U.valᴴ (d • (1 : Op X)) ≤ M from by
      convert hh using 1
      unfold sand
      rw [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
        rot_left,Matrix.one_mul,Matrix.mul_assoc,rot_left,Matrix.mul_one])

theorem lower_subsequence [Nonempty X] {A : ℕ → Op X} {B : Op X}
    (ha : Tendsto A atTop (𝓝 B)) (hp : ∀ n, (A n).PosSemidef) (hb : B.PosDef) :
    ∃ (φ : ℕ → ℕ) (d : ℂ), StrictMono φ ∧ 0 < d ∧
      ∀ᶠ n in atTop, d • (1 : Op X) ≤ A (φ n) := by
  choose U p hU using fun n => diagonalize (hp n)
  let : FirstCountableTopology (Rot X) :=
    (show Topology.IsInducing (Y := X → X → ℂ) (fun a : Rot X => fun i j => a.val i j)
      from ⟨rfl⟩).firstCountableTopology
  let : CompactSpace (Rot X) := compact_rot
  obtain ⟨V,φ,hφ,hu⟩ := CompactSpace.tendsto_subseq U
  obtain ⟨q,hq,hp'⟩ := diagonal_tendsto (p := p ∘ φ) hu
    (ha.comp hφ.tendsto_atTop) (fun k => hU (φ k))
  have hd : (diagonal q).PosDef := by
    rw [← hq]
    have hi : Function.Injective V.valᴴ.mulVec := by
      intro x y hx
      have hh := congrArg (V.val *ᵥ ·) hx
      simpa only [Matrix.mulVec_mulVec,rot_right,Matrix.one_mulVec] using hh
    have he := hb.conjTranspose_mul_mul_same hi
    rwa [Matrix.conjTranspose_conjTranspose] at he
  have hn (i : X) : 0 < (q i).re :=
    (Complex.pos_iff.mp (by simpa using hd.diag_pos (i := i) : 0 < q i)).1
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => (q i).re)
    Finset.univ_nonempty
  have hh : 0 < (q i).re/2 := half_pos (hn i)
  refine ⟨φ,((q i).re/2 : ℝ),hφ,Complex.pos_iff.mpr ⟨hh,rfl⟩,?_⟩
  have he : ∀ᶠ n in atTop, ∀ j, (q i).re/2 < (p (φ n) j).re := by
    apply eventually_all.mpr
    intro j
    have hlt : (q i).re/2 < (q j).re := (half_lt_self (hn i)).trans_le (hi j (mem_univ _))
    exact ((Complex.continuous_re.tendsto _).comp
      (tendsto_pi_nhds.mp hp' j)).eventually (lt_mem_nhds hlt)
  filter_upwards [he] with n hn'
  apply sand_floor _ (hU (φ n))
  intro j
  have he' := (hp (φ n)).mul_mul_conjTranspose_same (U (φ n)).val
  change (sand _ _).PosSemidef at he'
  rw [hU] at he'
  have hne : 0 ≤ p (φ n) j := Matrix.posSemidef_diagonal_iff.mp he' j
  exact Complex.le_def.mpr ⟨(hn' j).le,by simpa using (Complex.nonneg_iff.mp hne).2⟩

end Holant.Six
