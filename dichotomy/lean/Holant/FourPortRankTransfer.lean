import Holant.FourPortRankCriterion
import Holant.ZariskiConstructible
import Holant.ZariskiRankChart

/-! Ordinary and complex Zariski closure agree on the exact four-port rank
strata of an algebraic tensor family. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Matrix Set

variable {I J X Y : Type}

private theorem regular_squarePadding {M : (I → ℂ) → Matrix X Y ℂ}
    (hM : ∀ i j, Regular (fun x => M x i j)) (i j : X ⊕ Y) :
    Regular (fun x => squarePadding (M x) i j) := by
  rcases i with i | i <;> rcases j with j | j
  · exact Regular.const 0
  · exact hM i j
  · exact Regular.const 0
  · exact Regular.const 0

theorem rectangular_rank_sublevel_hull [Fintype X] [Fintype Y]
    {M : (I → ℂ) → Matrix X Y ℂ} (hM : ∀ i j, Regular (fun x => M x i j))
    (n : ℕ) : hull {x | (M x).rank ≤ n} = {x | (M x).rank ≤ n} := by
  classical
  simpa only [squarePadding_rank] using rank_sublevel_hull (regular_squarePadding hM) n

theorem rectangular_rank_test_at [Fintype X] [Fintype Y]
    {M : (I → ℂ) → Matrix X Y ℂ} (hM : ∀ i j, Regular (fun x => M x i j))
    {x : I → ℂ} {n : ℕ} (hx : n ≤ (M x).rank) :
    ∃ g : (I → ℂ) → ℂ, Regular g ∧ g x ≠ 0 ∧ ∀ w, g w ≠ 0 → n ≤ (M w).rank := by
  classical
  have hx' : n ≤ (squarePadding (M x)).rank := by simpa only [squarePadding_rank] using hx
  simpa only [squarePadding_rank] using rank_test_at (regular_squarePadding hM) hx'

theorem closure_eq_hull_exact_ranks [Fintype I] [Fintype J]
    {S : Set (I → ℂ)} (hS : hull S = S) {ranks : (I → ℂ) → J → ℕ}
    (hsublevel : ∀ j n, hull {x | ranks x j ≤ n} = {x | ranks x j ≤ n})
    (htest : ∀ x j n, n ≤ ranks x j →
      ∃ g : (I → ℂ) → ℂ, Regular g ∧ g x ≠ 0 ∧ ∀ w, g w ≠ 0 → n ≤ ranks w j)
    (r : J → ℕ) : closure {x | x ∈ S ∧ ranks x = r} = hull {x | x ∈ S ∧ ranks x = r} := by
  let T := {x | x ∈ S ∧ ∀ j, ranks x j ≤ r j}
  let U := {x | x ∈ S ∧ ranks x = r}
  have hT : hull T = T := by
    apply Subset.antisymm _ (subset_hull T)
    intro x hx
    have hTS : T ⊆ S := fun _ hw => hw.1
    have hs := hull_mono hTS hx
    rw [hS] at hs
    refine ⟨hs, fun j => ?_⟩
    have hsub : T ⊆ {x | ranks x j ≤ r j} := fun _ hw => hw.2 j
    have hj := hull_mono hsub hx
    rwa [hsublevel j] at hj
  have hUT : U ⊆ T := fun _ hx => ⟨hx.1, fun j => (congrFun hx.2 j).le⟩
  apply closure_eq_hull_principal_neighborhoods hT hUT
  intro x hx
  choose g hg hne htest' using fun j => htest x j (r j) (congrFun hx.2 j).symm.le
  refine ⟨fun w => ∏ j, g j w, Regular.prod hg,
    Finset.prod_ne_zero_iff.mpr (fun j _ => hne j), ?_⟩
  intro w hw
  refine ⟨hw.1.1, funext fun j => le_antisymm (hw.1.2 j) (htest' j w ?_)⟩
  exact Finset.prod_ne_zero_iff.mp hw.2 j (Finset.mem_univ j)

end Holant.Interpolation

namespace Holant.Channel

open Interpolation Matrix
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D]

theorem closure_eq_hull_fourPortStratum {S : Set (Four D)} (hS : hull S = S)
    (r : ℕ × ℕ × ℕ) : closure (fourPortStratum S r) = hull (fourPortStratum S r) := by
  classical
  let A (T : Four D) := flatten (Marginal.split T)
  let B (T : Four D) := secondFlat T
  let C (T : Four D) := diagramMatrix T
  have hA (i j : _) : Regular (fun T => A T i j) := Regular.var _
  have hB (i j : _) : Regular (fun T => B T i j) := Regular.var _
  have hC (i j : _) : Regular (fun T => C T i j) := Regular.var _
  let ranks (x : Four D) : Fin 3 → ℕ := ![(A x).rank, (B x).rank, (C x).rank]
  let target : Fin 3 → ℕ := ![r.1, r.2.1, r.2.2]
  have heq : fourPortStratum S r = {x | x ∈ S ∧ ranks x = target} := by
    ext x
    have ha : (splitJoint x).rank = (A x).rank := by
      rw [splitJoint, choi_flatten, Matrix.rank_self_mul_conjTranspose]
    have hb : (left (splitJoint x)).rank = (B x).rank := rank_secondFlat x
    refine and_congr_right fun _ => ?_
    rw [fourPortRanks, ha, hb]
    constructor
    · intro h
      funext j
      fin_cases j
      · exact congrArg Prod.fst h
      · exact congrArg (fun p => p.2.1) h
      · exact congrArg (fun p => p.2.2) h
    · intro h
      exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  rw [heq]
  apply closure_eq_hull_exact_ranks hS (ranks := ranks) _ _ target
  · intro j n
    fin_cases j
    · exact rectangular_rank_sublevel_hull hA n
    · exact rectangular_rank_sublevel_hull hB n
    · exact rectangular_rank_sublevel_hull hC n
  · intro x j n hx
    fin_cases j
    · exact rectangular_rank_test_at hA hx
    · exact rectangular_rank_test_at hB hx
    · exact rectangular_rank_test_at hC hx

theorem noFourPortRankLoss_of_pass [DecidableEq D] [Nonempty D] {S : Set (Four D)}
    (hS : hull S = S) (hpass : ∀ T ∈ S, Marginal.Pass (Marginal.split T)) :
    NoFourPortRankLoss S := by
  intro a b r s hs
  rw [← closure_eq_hull_fourPortStratum hS]
  exact no_euclidean_fourPort_rank_loss hpass a b r s hs

end Holant.Channel
