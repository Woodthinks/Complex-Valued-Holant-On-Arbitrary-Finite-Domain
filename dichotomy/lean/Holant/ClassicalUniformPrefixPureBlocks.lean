import Holant.ClassicalUniformPrefixPairIdentity
import Holant.ClassicalUniformPrefixKraus

/-! The partner consumes the distinguished register, leaving the full
single sector on its squared coordinate. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  [∀ i,DecidableEq (D i)] {f : Config D → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)


theorem middle_paired_rank (nontrivial : 1 < ready.ranks.dim j)
    (paired : ¬ ready.ranks.independent j {W.i}) : (skip (W.middleDensity K)).rank = 1 := by
  rw [W.middle_skip K]
  have outside : j ∉ ({W.i} : Finset I) := by simp [W.ne.symm]
  have eq : skip W.density = reduced f ((Bundle.one D W.i).add j outside) := by
    refine reduced_skip f _ (Bundle.view D W.s) W.three (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · simp [W.outside,W.fresh]
    · ext x
      simp
  rw [eq,← ready.pos,Finset.pair_comm]
  exact ((ready.ranks.pair nontrivial W.ne).resolve_left paired).2

theorem middle_paired_blocks (nontrivial : 1 < ready.ranks.dim j)
    (old : ready.ranks.independent j W.s)
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (paired : ¬ ready.ranks.independent j {W.i})
    (N : Blocks (D j × D j) (Fin K.dim × Fin K.dim)) {c : ℂ} (live : c ≠ 0)
    (rho : N.rho = c • register (W.middleDensity K)
      (root (reduced f (Bundle.one D j))) (root K.density)) :
    ∀ i,MatchedSpace.block N i = 1 := by
  let A := root (reduced f (Bundle.one D j))
  let B := root K.density
  let R := W.middleDensity K
  have hu : IsUnit A := (root_pd (ready.full j)).isUnit
  have hv : IsUnit B := (root_pd K.density_positive).isUnit
  have comm : Communicates R A B N.rho := by rw [rho]; exact register_communicates R A B hu hv live
  have full := full_left N.rho_pos comm hu hv (W.middle_change_surjective K nontrivial dependent)
  have prefixEq : right (left R) = K.density := by
    rw [W.middle_left_independent K nontrivial old,PrefixSupport.jointDensity,right_tensor,
      reduced_trace f (Bundle.one D j) ready.normalized,one_smul]
  have norm : trace (right (left R)) = 1 := by rw [prefixEq,W.prefix_density_trace K]
  have product (M : Op (D W.i)) : contraction R M = contraction (skip R) M ⊗ₖ (B*B) := by
    rw [contraction_of_pure_pair R (W.middleDensity_positive K) norm
      (W.middle_paired_rank K nontrivial paired),prefixEq,
      show B*B = K.density from root_sq K.density_positive.posSemidef]
  exact MatchedSpace.block_of_right_rank_one N full
    (right_rank_of_slices _ (communicating_pair_identity R A B N.rho hu hv comm product))

end Holant.Pauli.Change.PrefixWindow
