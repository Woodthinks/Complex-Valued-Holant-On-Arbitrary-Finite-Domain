import Holant.ClassicalInside

/-!
# Compatible logical and physical bundles

A slice map is defined by its entries on the full tensor, where all
incidence indices are visible. The same formula handles singleton
positions, complementary subsets and any parenthesized tensor product.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I X Y Z W : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  {s t u : Finset I}
  (U : ∀ i, Matrix (B i) (K i) ℂ)

structure Along [Fintype X] [DecidableEq Y]
    (M : Bundle B s X) (N : Bundle K s Y) (A : Matrix X Y ℂ) : Prop where
  iso : Aᴴ * A = 1
  entries : ∀ x y, A (M.read x) (N.read y) = ∏ i ∈ s, U i (x i) (y i)

namespace Along

variable (hu : ∀ i, (U i)ᴴ * U i = 1)

include hu in
omit [Fintype I] [∀ i, Fintype (K i)] in
theorem single (i : I) : Along U (one B i) (one K i) (U i) :=
  ⟨hu i,fun _ _ => (Finset.prod_singleton _ _).symm⟩

def slice (s : Finset I) : Matrix (Slice B s) (Slice K s) ℂ :=
  kron (X := fun i : s => B i) (Y := fun i : s => K i) (fun i => U i)

include hu in
omit [Fintype I] [∀ i, Fintype (K i)] in
theorem standard (s : Finset I) :
    Along U (view B s) (view K s) (slice U s) where
  iso := kron_iso _ (fun i => hu i)
  entries x y := Finset.prod_coe_sort (f := fun i => U i (x i) (y i)) s

include hu in
omit [Fintype I] [∀ i, Fintype (K i)] in
theorem ordered [Fintype Y] [DecidableEq Y] (N : Bundle K s Y) :
    ∃ A, Along U (view B s) N A := by
  let e := N.equiv (view K s)
  let A := (slice U s).submatrix (Equiv.refl _) e
  have h := standard U hu s
  refine ⟨A,?_,?_⟩
  · unfold A
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      h.iso,Matrix.submatrix_one_equiv]
  intro x y
  change slice U s _ ((N.equiv (view K s)) (N.read y)) = _
  rw [N.equiv_read]
  exact h.entries _ _

variable {U} [Fintype X] [DecidableEq Y] [Fintype Z] [DecidableEq W]
  {M : Bundle B s X} {N : Bundle K s Y} {A : Matrix X Y ℂ}
  {M' : Bundle B t Z} {N' : Bundle K t W} {A' : Matrix Z W ℂ}

omit [Fintype I] [∀ i, Fintype (B i)] [∀ i, Fintype (K i)] [∀ i, Nonempty (B i)]
    [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)] in
theorem pair (h : Along U M N A) (k : Along U M' N' A')
    (hd : Disjoint s t) (he : u = s ∪ t) :
    Along U (M.pair M' hd he) (N.pair N' hd he) (A ⊗ₖ A') where
  iso := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.iso,k.iso,
      Matrix.one_kronecker_one]
  entries x y := by
    change A (M.read x) (N.read y) * A' (M'.read x) (N'.read y) = _
    rw [h.entries,k.entries,he,Finset.prod_union hd]

variable [Fintype Y] [Fintype W]

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)]
  [∀ i, DecidableEq (K i)] in
theorem reshape (h : Along U M N A) (k : Along U M' N' A') (he : t = sᶜ)
    (g : Config K → ℂ) :
    (kron U *ᵥ g) ∘ (M.split M' he).symm =
      (A ⊗ₖ A') *ᵥ (g ∘ (N.split N' he).symm) := by
  have hx (x : Config B) (y : Config K) :
      kron U x y = (A ⊗ₖ A') ((M.split M' he) x) ((N.split N' he) y) := by
    change (∏ i, U i (x i) (y i)) = A (M.read x) (N.read y) * A' (M'.read x) (N'.read y)
    rw [h.entries,k.entries,he,Finset.prod_mul_prod_compl]
  funext x
  refine Fintype.sum_equiv (N.split N' he) _ _ fun y => ?_
  dsimp only
  rw [hx,Equiv.apply_symm_apply,Function.comp_apply,Equiv.symm_apply_apply]

theorem reduce (hu : ∀ i, (U i)ᴴ * U i = 1) (h : Along U M N A) (g : Config K → ℂ) :
    reduced (kron U *ᵥ g) M = expand A (reduced g N) := by
  let L := view B sᶜ
  let Q := view K sᶜ
  have hl : reduced (kron U *ᵥ g) M =
      left (vecMulVec ((kron U *ᵥ g) ∘ (M.split L rfl).symm)
        (star ((kron U *ᵥ g) ∘ (M.split L rfl).symm))) := by
    ext
    rw [reduced_entry _ M L rfl]
    rfl
  have hq : reduced g N =
      left (vecMulVec (g ∘ (N.split Q rfl).symm) (star (g ∘ (N.split Q rfl).symm))) := by
    ext
    rw [reduced_entry _ N Q rfl]
    rfl
  have hw := standard U hu sᶜ
  rw [hl,hq,h.reshape hw rfl,← left_expand _ hw.iso,expand,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

end Along

end Change

end Holant.Pauli

