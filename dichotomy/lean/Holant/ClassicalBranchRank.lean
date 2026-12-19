import Holant.ClassicalSpan

/-!
# Faithful marginals on every nonzero block

The finest complete register criterion now yields positive definiteness
in intrinsic coordinates. The argument works independently for every
tuple of incidence choices at a local ket.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Change Change.Bundle Assembly

theorem intrinsic {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {U : Matrix X Y ℂ} {R : Op X} {T : Op Y}
    (hu : Uᴴ * U = 1) (hp : T.PosSemidef) (hr : R.PosSemidef)
    (he : R = expand U T) (hs : powerAt hr 0 = U * Uᴴ) : T.PosDef := by
  have hi := powerAt_expand hr hp hu he.symm 0
  have hx := congrArg (expand Uᴴ) (hi.symm.trans hs)
  rw [expand_pull hu,Channel.expand,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,hu,
    Matrix.one_mul,hu] at hx
  have hl : powerAt hp (-1) * T = 1 := by
    calc
      _ = powerAt hp (-1) * powerAt hp 1 := by rw [powerAt_one]
      _ = _ := by rw [powerAt_mul,neg_add_cancel,hx]
  exact hp.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_right (hl.symm ▸ isUnit_one :
    IsUnit (powerAt hp (-1) * T)))

variable {I : Type} [Fintype I] [DecidableEq I] {B J K : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (K i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}

omit [∀ i, DecidableEq (B i)] in
theorem nonzero_marginal {X : Type} [Fintype X]
    {s : Finset I} (A : Change.Bundle B s X) (hf : f ≠ 0) : reduced f A ≠ 0 := by
  obtain ⟨c,_,hn⟩ := normalize hf
  intro hz
  have he := reduced_trace (c • f) A hn
  rw [reduced_scale,hz,smul_zero,Matrix.trace_zero] at he
  exact zero_ne_one he

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  [∀ i, DecidableEq (J i)] {W : ∀ i, Op (B i)}

theorem branch_rank (H : Physical S) (hf : Available P S f)
    (h : ∀ i, Finest S (P i) (W i) (E i))
    (hs : ∀ i, SupportOf (reduced f (one B i)) (W i))
    (a : Config J) (U : ∀ i, Matrix (B i) (K i) ℂ)
    (hi : ∀ i, (U i)ᴴ * U i = 1) (hp : ∀ i, U i * (U i)ᴴ = E i (a i))
    (hn : (kron U)ᴴ *ᵥ f ≠ 0) (i : I) :
    (reduced ((kron U)ᴴ *ᵥ f) (one K i)).PosDef := by
  have he (j : I) := (h j).1.sectors
  have hc := project_cover he (f := f) (fun j => (h j).1.total.symm ▸ hs j) i
  rw [(h i).1.total] at hc
  have hl : project E f a ≠ 0 := by
    rw [onto_branch E f a U hp]
    intro hz
    have hx := congrArg (fun v => (kron U)ᴴ *ᵥ v) hz
    rw [Matrix.mulVec_mulVec,kron_iso U hi,Matrix.one_mulVec,Matrix.mulVec_zero] at hx
    exact hn hx
  have ht := local_full H (h i) he (fun j => (h j).1.gate) hf (single P i) hc
    (fun b => b i) (fun b => project_inside he f b i) a (nonzero_marginal _ hl)
  rw [← hp] at ht
  exact intrinsic (hi i) (reduced_psd _ _) (reduced_psd _ _)
    (project_reduced E f a U hi hp i) ht

end Conditional

end Holant.Pauli

