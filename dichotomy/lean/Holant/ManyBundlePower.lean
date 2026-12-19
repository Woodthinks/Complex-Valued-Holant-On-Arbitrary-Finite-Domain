import Holant.ManyBundleRank
import Holant.ManyPowerGram
import Holant.ManySingleWire
import Holant.Whole

/-! The physical positions of any bundled return diagram suffice to detect
a nonprojective channel. The two one-leg marginals of the limiting return
have full support after compression. Marginal ranks of the original
physical wires therefore persist and so does the rank on the first copy. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Channel Pauli Pauli.Change Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker

variable {C D X Z : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Bend a return in its original bundle after extending it by zero along the
isometry from the compressed support. -/
def bentGate (A : Matrix X Z ℂ) (T : Four Z) : Channel.Op (X × X) :=
  Channel.expand (A ⊗ₖ A) (shuffle (diagramMatrix T))

private def bentState (P : Placement C D X) (A : Matrix X Z ℂ) (T : Four Z) :
    (DoublePorts P → D) → ℂ :=
  gateKet ((P.pair P).encode (bentGate A T))

omit [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [DecidableEq Z] [Nonempty Z] in
private theorem bentState_continuous (P : Placement C D X) (A : Matrix X Z ℂ) :
    Continuous (bentState P A) := by
  apply continuous_pi
  intro x
  simp only [bentState,gateKet_encode]
  apply Continuous.matrix_elem
  have hd : Continuous (fun T : Four Z => shuffle (diagramMatrix T)) :=
    continuous_matrix fun _ _ => continuous_apply _
  exact (continuous_const.matrix_mul hd).matrix_mul continuous_const

omit [DecidableEq D] [DecidableEq X] [Nonempty Z] in
private theorem bentState_joint (P : Placement C D X) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (T : Four Z) :
    reduced (bentState P A T) (copyBundle P false) =
      Channel.expand (paired A A) (diagramMatrix T * (diagramMatrix T)ᴴ) := by
  rw [bentState, gate_reduced]
  exact gateGram_expand A ha (diagramMatrix T)

omit [DecidableEq D] [DecidableEq X] [Nonempty Z] in
private theorem bentState_left (P : Placement C D X) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (T : Four Z) :
    reduced (bentState P A T) (legBundle P (false,false)) =
      Channel.expand A (left (diagramMatrix T * (diagramMatrix T)ᴴ)) := by
  rw [← reduced_left _ (legBundle P (false,false)) (legBundle P (false,true))
    (leg_disjoint P (by decide)) (rfl : copySet P false = _)]
  change left (reduced (bentState P A T) (copyBundle P false)) = _
  rw [bentState_joint P ha, paired, left_expand _ (Six.bar_isometry ha)]

omit [DecidableEq D] [DecidableEq X] [Nonempty Z] in
private theorem bentState_right (P : Placement C D X) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (T : Four Z) :
    reduced (bentState P A T) (legBundle P (false,true)) =
      Channel.expand (Aᴴ)ᵀ (right (diagramMatrix T * (diagramMatrix T)ᴴ)) := by
  rw [← reduced_right _ (legBundle P (false,false)) (legBundle P (false,true))
    (leg_disjoint P (by decide)) (rfl : copySet P false = _)]
  change right (reduced (bentState P A T) (copyBundle P false)) = _
  rw [bentState_joint P ha, paired, Six.right_expand ha]

variable {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {K L : Type} [Fintype K] [Fintype L] [DecidableEq L] {W : K → Matrix Z L ℂ}

omit [DecidableEq X] in
/-- The physical single-wire tests force the channel on an arbitrarily
wide bundled return to be a projection, provided its positive powers
are available. -/
theorem projection_of_spot (P : Placement C D X) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (adjoint : ∀ M ∈ S, OpenCone S base Mᴴ) (hW : Supported W)
    (hpow : ∀ n : ℕ, 0 < n →
      (P.pair P).Allows S (bentGate A (bend (linear W ^ n))))
    (hspot : ∀ (i : C × Bool) {Y : Type} [Fintype Y] (Q : Placement C D Y)
      {R : Channel.Op (D × Y)}, ((spot D i).pair Q).Allows S R → Reader.Pass R) :
    IsProjection W := by
  let T := bend (expectation hW)
  let f (n : ℕ) := bentState P A (bend (linear W ^ n))
  let g := bentState P A T
  have hT : unitalTensor T := bend_unital (expectation_one hW)
  have hlim : Tendsto f atTop (𝓝 g) := ((bentState_continuous P A).tendsto T).comp (power_bend_tendsto hW)
  have hg : ∑ a, g a * star (g a) ≠ 0 := by
    rw [← reduced_trace_eq g (copyBundle P false), bentState_joint P ha,
      expand_trace (paired_isometry ha), ← right_trace]
    exact (gram_right_posDef hT).trace_pos.ne'
  have hav : ∀ᶠ n in atTop,
      Assembly.Available (wirePlacement (P.pair P).bundle D) S (f n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact gateKet_available adjoint (hpow n hn)
  have hs (i : DoublePorts P) (hi : i ∈ copySet P false) :
      ∀ᶠ n in atTop, (reduced (f n) (Change.Bundle.one (fun _ => D) i)).rank =
        (reduced g (Change.Bundle.one (fun _ => D) i)).rank := by
    apply reduced_rank_eventually_of_domination _ hlim
    rcases Finset.mem_union.mp hi with hi | hi
    · have hh (n : ℕ) : ∃ a : ℂ, reduced (f n) (legBundle P (false,false)) ≤
          a • reduced g (legBundle P (false,false)) := by
        rw [show f n = bentState P A (bend (linear W ^ n)) from rfl,
          show g = bentState P A T from rfl, bentState_left P ha, bentState_left P ha]
        exact expand_dominated A (left_pos (Matrix.posSemidef_self_mul_conjTranspose _))
          (gram_left_posDef hT)
      exact Eventually.of_forall fun n => (hh n).imp fun _ h => reduced_one_le _ hi h
    · have hh (n : ℕ) : ∃ a : ℂ, reduced (f n) (legBundle P (false,true)) ≤
          a • reduced g (legBundle P (false,true)) := by
        rw [show f n = bentState P A (bend (linear W ^ n)) from rfl,
          show g = bentState P A T from rfl, bentState_right P ha, bentState_right P ha]
        exact expand_dominated (Aᴴ)ᵀ (right_pos (Matrix.posSemidef_self_mul_conjTranspose _))
          (gram_right_posDef hT)
      exact Eventually.of_forall fun n => (hh n).imp fun _ h => reduced_one_le _ hi h
  have hr := available_bundle_rank wireSite hlim hg hav (fun i => hspot (wireSite i)) (copySet P false) hs
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and hr).exists
  rw [reduced_rank (f n) _ (copyBundle P false), reduced_rank g _ (copyBundle P false)] at he
  change (reduced (bentState P A _) (copyBundle P false)).rank =
    (reduced (bentState P A T) (copyBundle P false)).rank at he
  rw [bentState_joint P ha, bentState_joint P ha, rank_expand (paired_isometry ha),
    rank_expand (paired_isometry ha), Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_self_mul_conjTranspose] at he
  exact (projection_iff_diagramMatrix_rank hW n hn).mpr he

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype K] [Fintype L] [DecidableEq L] in
/-- Every positive test on the physical cone follows from those whose
first bundle is a single original wire. -/
theorem positive_of_spot {Y : Type} [Fintype Y] [DecidableEq Y]
    (one : 1 ∈ S) (ports : ∀ c, Nonempty (base.port c))
    (adjoint : ∀ M ∈ S, OpenCone S base Mᴴ)
    (hspot : ∀ (i : C × Bool) {U : Type} [Fintype U] (Q : Placement C D U)
      {R : Channel.Op (D × U)}, ((spot D i).pair Q).Allows S R → Reader.Pass R)
    (P : Placement C D X) (Q : Placement C D Y) {M : Channel.Op (X × Y)}
    (hM : (P.pair Q).Allows S M) : Reader.Pass M := by
  intro hps hn
  have ht : 0 < trace M :=
    lt_of_le_of_ne hps.trace_nonneg (Ne.symm (mt hps.trace_eq_zero_iff.mp hn))
  let M' := (trace M)⁻¹ • M
  have hM' : (P.pair Q).Allows S M' := by
    change (P.pair Q).Allows S ((trace M)⁻¹ • M)
    rw [Placement.Allows, Placement.encode_smul]
    exact OpenCone.smul hM _
  have hM'ps : M'.PosSemidef := hps.smul (inv_nonneg.mpr ht.le)
  have hM't : trace M' = 1 := by
    change trace ((trace M)⁻¹ • M) = 1
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  obtain ⟨V,hV⟩ := exists_choi hM'ps
  rw [← hV] at hM' hM't
  obtain ⟨m,n,A,B,W,c,hc⟩ := normalized_criterion V hM't
  have hWt : trace (choi W) = 1 := c.trace.trans hM't
  let : Nonempty (Fin m) := by
    by_contra! hn₀
    simp [Matrix.trace] at hWt
  let R := Six.Rules.given one ports adjoint
  have hpow : R.powers := fun h hN t => allows_powers hN (powerAt_hull h t)
  have hP : IsProjection W := projection_of_spot P c.first adjoint c.active (fun k hk => by
    rw [bentGate,diagramMatrix_bend]
    exact Six.Rules.ambient_power hpow c hM' k hk) hspot
  refine ⟨(trace M)⁻¹,inv_ne_zero ht.ne',?_⟩
  change Matched M'
  rw [← hV]
  exact hc.mpr hP

section Whole

omit [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  [Fintype K] [Fintype L] [DecidableEq L] in
/-- The whole-graph condition can be tested with a single original physical
wire on the first side of each positive test. -/
theorem whole_of_spot {F : Alphabet D}
    (h : ∀ (G : Instance F) (R : Representative G) (i : Color G × Bool)
      {Y : Type} [Fintype Y] (Q : Placement (Color G) D Y)
      {M : Channel.Op (D × Y)},
      ((spot D i).pair Q).Allows (start R.val) M → Reader.Pass M) :
    Whole F := by
  intro G R
  refine ⟨start_one R.val,fun _ => ⟨()⟩,balanced_start R.balanced,?_⟩
  intro X Y _ _ P Q M hM
  classical
  exact positive_of_spot (start_one R.val) (fun _ => ⟨()⟩)
    (balanced_start R.balanced) (h G R) P Q hM

omit [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  [Fintype K] [Fintype L] [DecidableEq L] in
/-- Transfer from the original alphabet to every positive test, using the
complex algebraic closedness of the four-port passing locus. -/
theorem whole_of_directed_of_hull {F : Alphabet D}
    (closed : Interpolation.hull {V : Four D | Directed.PassesBase V} = {V | Directed.PassesBase V})
    (hF : Directed.Passes F) : Whole F := by
  apply whole_of_spot
  intro G R i Y _ Q M hM
  classical
  exact spot_positive_of_directed closed hF R.limit R.balanced i Q hM

end Whole

end Holant.Many
