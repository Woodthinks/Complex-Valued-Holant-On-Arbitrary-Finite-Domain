import Holant.ChannelRankStratum
import Holant.RankStratum

/-! The exact rank-stratum obstruction for a four-port cone is invariant
under field automorphisms. Raw flattenings let the transfer avoid complex
conjugation, even though the Euclidean rank bound uses positive marginals. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Matrix

variable {I J : Type}

def squarePadding (M : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.fromBlocks 0 M 0 0

theorem squarePadding_rank [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    (squarePadding M).rank = M.rank := by
  classical
  let P : Matrix (I ⊕ J) I ℂ := Matrix.of fun p i =>
    p.elim (fun a => if a = i then 1 else 0) (fun _ => 0)
  let Q : Matrix J (I ⊕ J) ℂ := Matrix.of fun j p =>
    p.elim (fun _ => 0) (fun b => if j = b then 1 else 0)
  have h : squarePadding M = P * M * Q := by
    ext a b
    cases a <;> cases b <;>
      simp [P, Q, squarePadding, Matrix.mul_apply, ite_mul, mul_ite]
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · exact Matrix.rank_submatrix_le (squarePadding M) Sum.inl Sum.inr

theorem rectangular_rank_map_equiv [Fintype I] [Fintype J]
    (σ : ℂ ≃+* ℂ) (M : Matrix I J ℂ) : (M.map σ).rank = M.rank := by
  classical
  have h : squarePadding (M.map σ) = (squarePadding M).map σ := by
    ext a b
    cases a <;> cases b <;> simp [squarePadding]
  rw [← squarePadding_rank (M.map σ), ← squarePadding_rank M, h, matrix_rank_map_equiv]

theorem scaling_map_equiv (σ : ℂ ≃+* ℂ) (S : Set (I → ℂ)) :
    scaling ((fun x => σ ∘ x) '' S) = (fun x => σ ∘ x) '' scaling S := by
  ext y
  constructor
  · rintro ⟨a, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨σ.symm a • x, ⟨_, x, hx, rfl⟩, ?_⟩
    funext i
    simp [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨_, ⟨a, x, hx, rfl⟩, rfl⟩
    refine ⟨σ a, σ ∘ x, ⟨x, hx, rfl⟩, ?_⟩
    funext i
    simp [Function.comp_apply, Pi.smul_apply, smul_eq_mul]

theorem cone_map_equiv (σ : ℂ ≃+* ℂ) (S : Set (I → ℂ)) :
    cone ((fun x => σ ∘ x) '' S) = (fun x => σ ∘ x) '' cone S := by
  unfold cone
  rw [scaling_map_equiv, hull_map_equiv]

end Holant.Interpolation

namespace Holant.Channel

open Matrix Interpolation Filter Topology
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D]

def secondFlat (T : Four D) : Matrix (D × D × D) D ℂ :=
  Matrix.of fun p i => Marginal.split T p.1 i p.2

theorem rank_secondFlat (T : Four D) :
    (left (splitJoint T)).rank = (secondFlat T).rank := by
  have h : companion (Marginal.split T) = (secondFlat T)ᴴᵀ := by
    ext i j
    rfl
  rw [splitJoint, left_companion, Matrix.rank_conjTranspose_mul_self, h,
    Matrix.rank_transpose, Matrix.rank_conjTranspose]

/-- The ranks of positions one and two, followed by the rank of their
joint bipartition against the last two positions. -/
def fourPortRanks (T : Four D) : ℕ × ℕ × ℕ :=
  ((splitJoint T).rank, (left (splitJoint T)).rank, (diagramMatrix T).rank)

theorem fourPortRanks_map (σ : ℂ ≃+* ℂ) (T : Four D) :
    fourPortRanks (σ ∘ T) = fourPortRanks T := by
  have hf (U : Four D) : (splitJoint U).rank = (flatten (Marginal.split U)).rank := by
    rw [splitJoint, choi_flatten, Matrix.rank_self_mul_conjTranspose]
  have h₁ : flatten (Marginal.split (σ ∘ T)) = (flatten (Marginal.split T)).map σ := by
    ext i j
    rfl
  have h₂ : secondFlat (σ ∘ T) = (secondFlat T).map σ := by
    ext i j
    rfl
  have h₃ : diagramMatrix (σ ∘ T) = (diagramMatrix T).map σ := by
    ext i j
    rfl
  simp only [fourPortRanks, hf, rank_secondFlat, h₁, h₂, h₃, rectangular_rank_map_equiv]

/-- Exact-rank stratum inside a prescribed set of four-port tensors. -/
def fourPortStratum (S : Set (Four D)) (r : ℕ × ℕ × ℕ) : Set (Four D) :=
  {T | T ∈ S ∧ fourPortRanks T = r}

theorem fourPortStratum_map (σ : ℂ ≃+* ℂ) (S : Set (Four D)) (r : ℕ × ℕ × ℕ) :
    fourPortStratum ((fun x => σ ∘ x) '' S) r = (fun x => σ ∘ x) '' fourPortStratum S r := by
  ext T
  constructor
  · rintro ⟨⟨U, hU, rfl⟩, hr⟩
    refine ⟨U, ⟨hU, ?_⟩, rfl⟩
    exact (fourPortRanks_map σ U).symm.trans hr
  · rintro ⟨U, ⟨hU, hr⟩, rfl⟩
    exact ⟨⟨U, hU, rfl⟩, (fourPortRanks_map σ U).trans hr⟩

/-- The Zariski hull of a fixed rank stratum contains no point of the
same set with unchanged single ranks and smaller joint rank. -/
def NoFourPortRankLoss (S : Set (Four D)) : Prop :=
  ∀ (a b r s : ℕ), s < r →
    Disjoint (hull (fourPortStratum S (a, b, r))) (fourPortStratum S (a, b, s))

theorem noFourPortRankLoss_map (σ : ℂ ≃+* ℂ) (S : Set (Four D)) :
    NoFourPortRankLoss ((fun x => σ ∘ x) '' S) ↔ NoFourPortRankLoss S := by
  have inj : Function.Injective (fun x : Four D => σ ∘ x) :=
    fun x y h => funext fun i => σ.injective (congrFun h i)
  simp only [NoFourPortRankLoss, fourPortStratum_map, hull_map_equiv, Set.disjoint_image_iff inj]

variable [DecidableEq D] [Nonempty D]

theorem no_euclidean_fourPort_rank_loss {S : Set (Four D)}
    (h : ∀ T ∈ S, Marginal.Pass (Marginal.split T)) (a b r s : ℕ) (hs : s < r) :
    Disjoint (closure (fourPortStratum S (a, b, r))) (fourPortStratum S (a, b, s)) := by
  apply Set.disjoint_left.mpr
  intro T hT hsT
  obtain ⟨hST, hrT⟩ := hsT
  have ht₁ : (splitJoint T).rank = a := congrArg Prod.fst hrT
  have ht₂ : (left (splitJoint T)).rank = b := congrArg (fun p => p.2.1) hrT
  have ht₃ : (diagramMatrix T).rank = s := congrArg (fun p => p.2.2) hrT
  have he := four_port_rank_of_mem_closure hT
    (fun U hU => h U hU.1)
    (fun _ hU => (congrArg Prod.fst hU.2).trans ht₁.symm)
    (fun _ hU => (congrArg (fun p => p.2.1) hU.2).trans ht₂.symm)
    (fun _ hU => congrArg (fun p => p.2.2) hU.2)
  exact hs.ne (ht₃.symm.trans he)

omit [Nonempty D] in
/-- For a supported channel whose positive powers occur in a closed
four-port family, the absence of rank loss forces idempotence. -/
theorem isProjection_of_noFourPortRankLoss
    {Y K : Type} [Fintype Y] [Fintype K] [DecidableEq Y] {V : K → Matrix D Y ℂ}
    (h : Supported V) {S : Set (Four D)} (hclosed : IsClosed S) (hr : NoFourPortRankLoss S)
    (hpow : ∀ n : ℕ, 0 < n → bend (linear V ^ n) ∈ S) : IsProjection V := by
  by_contra hnot
  let A (n : ℕ) := bend (linear V ^ n)
  let B := bend (expectation h)
  let p := fourPortRanks B
  let r := (diagramMatrix (A 1)).rank
  have hmono : p.2.2 < r := (nonprojection_rank_loss h hnot Nat.zero_lt_one).2.2
  have ht : Filter.Tendsto A Filter.atTop (𝓝 B) := power_bend_tendsto h
  have hRank (n : ℕ) (hn : 0 < n) : (diagramMatrix (A n)).rank = r := by
    change (diagramMatrix (bend (linear V ^ n))).rank =
      (diagramMatrix (bend (linear V ^ (1 : ℕ)))).rank
    rw [diagramMatrix_bend, diagramMatrix_bend, matrixAt_rank pack (coordinates h.target),
      matrixAt_rank pack (coordinates h.target), linear_power_model h n, linear_power_model h 1,
      power_rank h n hn, power_rank h 1 Nat.zero_lt_one]
  have hp : ∀ᶠ n in Filter.atTop, A n ∈ fourPortStratum S (p.1, p.2.1, r) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hl := nonprojection_rank_loss h hnot hn
    refine ⟨hpow n hn, ?_⟩
    change ( (splitJoint (A n)).rank, (left (splitJoint (A n))).rank, (diagramMatrix (A n)).rank) =
      ((splitJoint B).rank, (left (splitJoint B)).rank, r)
    rw [hl.1, hl.2.1, hRank n hn]
  have hB : B ∈ S := hclosed.mem_of_tendsto ht (hp.mono fun _ hh => hh.1)
  have hHull : B ∈ hull (fourPortStratum S (p.1, p.2.1, r)) :=
    (hull_closed _).mem_of_tendsto ht (hp.mono fun _ hh => subset_hull _ hh)
  exact Set.disjoint_left.mp (hr p.1 p.2.1 r p.2.2 hmono) hHull
    (show B ∈ fourPortStratum S p from ⟨hB, rfl⟩)

end Holant.Channel
