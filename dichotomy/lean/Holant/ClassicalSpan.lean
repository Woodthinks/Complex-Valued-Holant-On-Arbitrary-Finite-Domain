import Holant.ClassicalBranches

/-!
# Coverage by local components

The projected kets sum to the original ket. A map fixing every
projected marginal fixes the columns of every projected flattening,
hence it fixes the original marginal and its full support projection.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Change Change.Bundle Assembly

variable {I : Type} [Fintype I] [DecidableEq I] {B J K : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (K i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}

theorem superpose (E : ∀ i, J i → Op (B i))
    (h : ∀ i, (∑ j, E i j) * reduced f (one B i) = reduced f (one B i)) :
    ∑ a, project E f a = f := by
  unfold project
  rw [← Matrix.sum_mulVec,family_sum]
  exact fixed _ _ h

omit [∀ i, Fintype (J i)] [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)]
    [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (K i)] in
theorem onto_branch (E : ∀ i, J i → Op (B i)) (f : Config B → ℂ)
    (a : Config J) (U : ∀ i, Matrix (B i) (K i) ℂ)
    (hp : ∀ i, U i * (U i)ᴴ = E i (a i)) :
    project E f a = kron U *ᵥ ((kron U)ᴴ *ᵥ f) := by
  rw [project,family,Matrix.mulVec_mulVec,kron_star,kron_mul]
  simp only [hp]

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (B i)] in
theorem project_reduced (E : ∀ i, J i → Op (B i)) (f : Config B → ℂ)
    (a : Config J) (U : ∀ i, Matrix (B i) (K i) ℂ)
    (hi : ∀ i, (U i)ᴴ * U i = 1) (hp : ∀ i, U i * (U i)ᴴ = E i (a i)) (j : I) :
    reduced (project E f a) (one B j) =
      expand (U j) (reduced ((kron U)ᴴ *ᵥ f) (one K j)) := by
  rw [onto_branch E f a U hp,reduced_expand U hi]

omit [∀ i, Fintype (J i)] in
theorem project_inside (h : ∀ i, Sectors (E i)) (f : Config B → ℂ) (a : Config J) (j : I) :
    E j (a j) * reduced (project E f a) (one B j) = reduced (project E f a) (one B j) := by
  let W := fun i => (h i).basis
  let U := fun i => (W i).inc (a i)
  let K := fun i => Fin ((W i).n (a i))
  have (i : I) : Nonempty (K i) := ⟨⟨0,(W i).live _⟩⟩
  have hi (i : I) : (U i)ᴴ * U i = 1 := (W i).iso _
  have hp (i : I) : U i * (U i)ᴴ = E i (a i) := (W i).proj _
  rw [project_reduced E f a U hi hp,← hp]
  exact Inside.supported (hi j) _

theorem project_cover (h : ∀ i, Sectors (E i))
    (hs : ∀ i, SupportOf (reduced f (one B i)) (∑ j, E i j)) (i : I) :
    Covers (∑ j, E i j) (fun a => reduced (project E f a) (one B i)) := by
  refine ⟨(hs i).hermitian,fun a => ?_,fun Q hq => ?_⟩
  · have hv := project_inside h f a i
    calc
      _ = (∑ j, E i j) * (E i (a i) * reduced (project E f a) (one B i)) := by rw [hv]
      _ = _ := by rw [← Matrix.mul_assoc,(h i).sum_fix,hv]
  let A := one B i
  let T := view B ({i}ᶜ)
  have hu : unfoldAt f A T rfl = ∑ a, unfoldAt (project E f a) A T rfl := by
    ext x y
    rw [Matrix.sum_apply]
    exact congrFun (superpose E (f := f) (fun j => (hs j).fixed)).symm
      ((A.split T rfl).symm (x,y)) |>.trans (Finset.sum_apply _ _ _)
  have he : Q * unfoldAt f A T rfl = unfoldAt f A T rfl := by
    rw [hu,Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => fixes_columns (unfoldAt (project E f a) A T rfl) Q (hq a)
  have hf : Q * reduced f (one B i) = reduced f (one B i) := by
    rw [reduced_eq f _ T rfl,← Matrix.mul_assoc]
    exact congrArg (· * (unfoldAt f A T rfl)ᴴ) he
  have hr := reduced_psd f (one B i)
  rw [(hs i).eq_powerAt hr]
  exact support_fixed hr hf

end Conditional

end Holant.Pauli

