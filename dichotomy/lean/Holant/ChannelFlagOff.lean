import Holant.MatchedMarginal
import Holant.ChannelExpansion

/-!
# Rectangles inside the support of a matched state

In a product subspace inside the support of a matched state, the
left and right vectors can share only one common Schmidt index.
The compression is therefore a product, independently of the other
maximal product subspaces in the support.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {V : Type} [Fintype V] {A : Matrix X Z ℂ} {B : Matrix Y V ℂ} (M : Blocks X Y)

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem tensor_right_zero (h : A ⊗ₖ B = 0) (hn : A ≠ 0) : B = 0 := by
  by_contra he
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h'
    exact hn (Matrix.ext h')
  obtain ⟨k,l,hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra! h'
    exact he (Matrix.ext h')
  exact mul_ne_zero hij hkl (congrArg (fun P : Matrix (X × Y) (Z × V) ℂ => P (i,k) (j,l)) h)

abbrev shareL (u : M.AB) : Σ i, M.A i := ⟨u.1,u.2.1⟩

abbrev shareR (u : M.AC) : Σ i, M.A i := ⟨u.1,u.2.1⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem unmatched_zero (u : M.AB) (v : M.AC) (h : shareL M u ≠ shareR M v) :
    (M.L.unit u u ⊗ₖ M.R.unit v v) * M.rho = 0 := by
  rw [M.expansion]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Blocks.pair,← Matrix.mul_kronecker_mul,
    Frame.unit_mul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
    sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
  split_ifs with hu hv
  · subst u; subst v; exact (h rfl).elim
  all_goals simp

omit [Fintype Z] [Fintype V] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem excluded (hs : ∃ T, M.rho * T = A ⊗ₖ B) (u : M.AB)
    (hu : M.L.unit u u * A ≠ 0) (v : M.AC) (h : shareL M u ≠ shareR M v) :
    M.R.unit v v * B = 0 := by
  obtain ⟨T,hT⟩ := hs
  refine tensor_right_zero ?_ hu
  rw [Matrix.mul_kronecker_mul,← hT,← Matrix.mul_assoc,unmatched_zero _ _ _ h,Matrix.zero_mul]

omit [DecidableEq X] [DecidableEq Z] [Fintype Z] in
theorem left_kills {U : Type} [DecidableEq U] (F : Frame X U) (a d : U)
    (h : F.unit a a * A = 0) : Aᴴ * F.unit a d * A = 0 := by
  have e := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,F.unit_star,Matrix.conjTranspose_zero] at e
  have ha : F.unit a a * F.unit a d = F.unit a d := by simp [F.unit_mul]
  rw [← ha,← Matrix.mul_assoc,e,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq X] [DecidableEq Z] [Fintype Z] in
theorem right_kills {U : Type} [DecidableEq U] (F : Frame X U) (a d : U)
    (h : F.unit d d * A = 0) : Aᴴ * F.unit a d * A = 0 := by
  have ha : F.unit a d * F.unit d d = F.unit a d := by simp [F.unit_mul]
  rw [Matrix.mul_assoc,← ha,Matrix.mul_assoc _ (F.unit d d),h,Matrix.mul_zero,Matrix.mul_zero]

end Positive
end Holant.Channel.Filtration