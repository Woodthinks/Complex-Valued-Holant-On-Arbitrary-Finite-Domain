import Holant.ClassicalLicensedCut

/-!
# Removing the common positive spectator on a cut

A corner of a wire carries one slot via a rectangular isometry. If
all weighted slices belong to that slot, their full matrix units
also belong to the slot. Right multiplication by the shared positive
weight is injective on the corner, hence onto the slot algebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center Conditional MatchedSpace

variable {X Y A B Z C D : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Fintype Z] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

abbrev action (U : Matrix X (A × B) ℂ) := tensorMap U 1

omit [Fintype X] [DecidableEq A] in
theorem action_apply (U : Matrix X (A × B) ℂ) (T : Op A) :
    action U T = expand U (T ⊗ₖ (1 : Op B)) := rfl

omit [Fintype X] in
theorem action_one (U : Matrix X (A × B) ℂ) :
    action U 1 = U * Uᴴ := by
  rw [action_apply,Matrix.one_kronecker_one,expand,Matrix.mul_one]

omit [Fintype X] [DecidableEq A] in
theorem action_star (U : Matrix X (A × B) ℂ) (T : Op A) :
    (action U T)ᴴ = action U Tᴴ := by
  rw [action_apply,expand_star,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,action_apply]

variable {U : Matrix X (A × B) ℂ}

theorem action_mul (h : Uᴴ * U = 1) (T W : Op A) :
    action U T * action U W = action U (T * W) := by
  rw [action_apply,action_apply,action_apply,expand_mul h,← Matrix.mul_kronecker_mul,Matrix.mul_one]

theorem faithful [Nonempty B] (h : Uᴴ * U = 1) :
    Function.Injective (action U) := by
  intro T W e
  rw [action_apply,action_apply] at e
  have he := congrArg (expand Uᴴ) e
  rw [expand_pull h,expand_pull h] at he
  obtain ⟨b⟩ := ‹Nonempty B›
  ext a d
  simpa using congrArg (fun Z => Z (a,b) (d,b)) he

variable (M : Blocks X Y) (j : Fin M.n)

theorem chart_shared (a d : M.A j) :
    action (chart M j) (Matrix.single a d 1) = M.shared j a d := by
  have hx : Matrix.single a d (1 : ℂ) ⊗ₖ (1 : Op (M.B j)) =
      ∑ b : M.B j, Matrix.single (a,b) (d,b) 1 := by
    ext ⟨u,b⟩ ⟨v,c⟩
    simp [Matrix.one_apply,Matrix.sum_apply,Matrix.single_apply,ite_and]
    split_ifs <;> rfl
  rw [action_apply,hx,expand_sum]
  simp only [chart_unit,Blocks.shared]

def weight : Op X := tensorMap (chart M j) (beta M j) 1

theorem weighted (D : Op (M.A j)) :
    action (chart M j) D * weight M j = tensorMap (chart M j) (beta M j) D := by
  rw [action_apply,weight,tensorMap_apply,tensorMap_apply,expand_mul (chart_iso M j),
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem inverse_weight :
    ∃ E : Op X, weight M j * E = block M j := by
  let T : Op (M.B j) := diagonal (fun b => ((M.beta j).mass b)⁻¹)
  have ht : beta M j * T = 1 := by
    unfold T
    rw [beta,Matrix.diagonal_mul_diagonal]
    simp [(M.beta j).mass_ne_zero]
  refine ⟨tensorMap (chart M j) T 1,?_⟩
  rw [weight,tensorMap_apply,tensorMap_apply,expand_mul (chart_iso M j),
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,ht,Matrix.one_kronecker_one,expand,
    Matrix.mul_one,chart_proj]

variable [Nonempty B]

theorem right_surjective (h : Uᴴ * U = 1) (hb : U * Uᴴ = block M j) (T : Op A)
    (ht : action U T = weight M j) : Function.Surjective (fun V : Op A => V * T) := by
  let L : Op A →ₗ[ℂ] Op A :=
    ⟨⟨fun V => V * T,fun _ _ => Matrix.add_mul _ _ _⟩,fun _ _ => Matrix.smul_mul _ _ _⟩
  refine (LinearMap.injective_iff_surjective (f := L)).mp ?_
  intro P Q he
  change P * T = Q * T at he
  have hx := congrArg (action U) he
  rw [← action_mul h,← action_mul h,ht] at hx
  obtain ⟨E,hE⟩ := inverse_weight M j
  have he' := congrArg (fun W => W * E) hx
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hE,← hb,← action_one,action_mul h,action_mul h,
    Matrix.mul_one,Matrix.mul_one] at he'
  exact faithful h he'

theorem unweight (h : Uᴴ * U = 1) (hb : U * Uᴴ = block M j)
    (hs : sector M j ≤ LinearMap.range (action U)) (D : Op (M.A j)) :
    action (chart M j) D ∈ LinearMap.range (action U) := by
  rw [unit_range] at hs
  obtain ⟨T,ht⟩ := hs (LinearMap.mem_range_self (tensorMap (chart M j) (beta M j)) 1)
  obtain ⟨V,hv⟩ := hs (LinearMap.mem_range_self (tensorMap (chart M j) (beta M j)) D)
  obtain ⟨P,hp⟩ := right_surjective M j h hb T ht V
  change P * T = V at hp
  obtain ⟨E,hE⟩ := inverse_weight M j
  have he : action U P * weight M j = action (chart M j) D * weight M j := by
    rw [weighted,show weight M j = action U T from ht.symm,action_mul h,hp,hv]
  have hx := congrArg (fun W => W * E) he
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hE] at hx
  have fix {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
      (U : Matrix X (C × D) ℂ) (h : Uᴴ * U = 1) (hb : U * Uᴴ = block M j) (P : Op C) :
      action U P * block M j = action U P := by
    rw [← hb,← action_one,action_mul h,Matrix.mul_one]
  exact ⟨P,(fix U h hb P).symm.trans (hx.trans (fix _ (chart_iso M j) (chart_proj M j) D))⟩

end Slot

end Holant.Pauli

