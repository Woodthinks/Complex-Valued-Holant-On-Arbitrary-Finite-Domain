import Holant.ChannelNormalize

/-!
# The polynomial hull of normalized lifts

Multiplication by the corner determinant clears the inverse. The resulting
polynomial map descends to scalar-saturated hulls since normalization is
constant along every admissible scalar orbit.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]


open Rank

variable [Fintype X] [DecidableEq X] {P M N A : Op X}

theorem regular_adjugate {f : (Y → ℂ) → Op X}
    (hf : ∀ i j, Regular fun v => f v i j) (i j : X) :
    Regular (fun v => (f v).adjugate i j) := by
  unfold Regular at hf
  choose p hp using hf
  refine ⟨(Matrix.of p).adjugate i j,fun v => ?_⟩
  have he : (Matrix.of p).map (MvPolynomial.eval v) = f v := by ext; exact hp _ _ _
  change ((Matrix.of p).adjugate.map (MvPolynomial.eval v)) i j = _
  rw [← RingHom.mapMatrix_apply,RingHom.map_adjugate,RingHom.mapMatrix_apply,he]

theorem regular_corner (P A : Op X) (i j : X) :
    Regular fun v : X × X → ℂ => corner P (mat v * A) i j := by
  simp only [corner,Matrix.add_apply,Matrix.mul_apply,mat,Matrix.of_apply]
  exact (Regular.sum fun _ => (Regular.sum fun _ =>
    (Regular.const _).mul (Regular.sum fun _ =>
      (Regular.var _).mul (Regular.const _))).mul (Regular.const _)).add (Regular.const _)

def numerator (P M : Op X) := M * P * (corner P M).adjugate

theorem regular_numerator (P A : Op X) (p : X × X) :
    Regular fun v => tab (numerator P (mat v * A)) p := by
  simp only [tab,numerator,Matrix.mul_apply,mat,Matrix.of_apply]
  refine Regular.sum fun i => Regular.mul ?_ (regular_adjugate (regular_corner P A) i p.2)
  exact Regular.sum fun _ => (Regular.sum fun _ =>
    (Regular.var _).mul (Regular.const _)).mul (Regular.const _)

theorem numerator_eq (h : Through P M) :
    numerator P M = (corner P M).det • normal P M := by
  have hu := (show IsUnit (corner P M) from h)
  have he : (corner P M).adjugate = (corner P M).det • (corner P M)⁻¹ := by
    apply hu.mul_left_cancel
    rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)]
  rw [numerator,he,Matrix.mul_smul,normal]

theorem through_unscale (hp : P * P = P) {a : ℂ} (h : Through P (a • M)) :
    Through P M := by
  unfold Through at *
  rw [corner_smul hp,Matrix.isUnit_iff_isUnit_det,det_mul] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right h)

def lifts (P A : Op X) (R : Set (Op X)) : Set (Op X) :=
  {J | ∃ N ∈ R, Through P (N * A) ∧ normal P (N * A) = J}

theorem lifts_dense {R : Set (Op X)} (hp : P * P = P) (ha : Through P A)
    (hc : tab P ∈ cone (tab '' R)) :
    tab P ∈ cone (tab '' lifts P A R) := by
  let f := fun v : X × X → ℂ => tab (numerator P (mat v * A))
  let g := fun v : X × X → ℂ => (corner P (mat v * A)).det
  have h0 := through_left hp ha
  have hne : g (tab P) ≠ 0 := ((isUnit_iff_isUnit_det _).mp h0).ne_zero
  have hv := hull_restrict (g := g) (Regular.det (regular_corner P A))
    (show tab P ∈ hull (scaling (tab '' R)) from hc) hne
  have hf : f (tab P) ∈ cone (tab '' lifts P A R) := by
    refine hull_substitution (f := f) (regular_numerator P A) ?_ hv
    rintro _ ⟨⟨a,_,⟨N,hn,rfl⟩,rfl⟩,h⟩
    change (corner P ((a • N) * A)).det ≠ 0 at h
    rw [Matrix.smul_mul] at h
    have h₁ : Through P (a • (N * A)) :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have h₂ := through_unscale hp h₁
    change tab (numerator P ((a • N) * A)) ∈ cone _
    rw [Matrix.smul_mul,numerator_eq h₁,normal_scale hp h₂ h₁]
    have hm : tab (normal P (N*A)) ∈ cone (tab '' lifts P A R) :=
      subset_cone _ ⟨_,⟨N,hn,h₂,rfl⟩,rfl⟩
    exact cone_smul hm (corner P (a • (N*A))).det
  change tab (numerator P (P * A)) ∈ _ at hf
  rw [numerator_eq h0,normal_base hp ha] at hf
  change g (tab P) • tab P ∈ cone _ at hf
  have hz := cone_smul hf (g (tab P))⁻¹
  rwa [inv_smul_smul₀ hne] at hz

/-- A representative whose normalized lift lies in the span of an open
restriction at the prescribed projection. -/
theorem stable_lift {R : Set (Op X)} (hp : P * P = P) (hn : P ≠ 0)
    (ha : Through P A) (hc : tab P ∈ cone (tab '' R)) :
    ∃ T ⊆ scaling (tab '' lifts P A R), Stable T (tab P) ∧ ∃ N ∈ R,
      Through P (N * A) ∧ tab (normal P (N * A)) ∈ Submodule.span ℂ T := by
  obtain ⟨T,ht,he,hs⟩ := sparse_hull (show tab P ∈ hull (scaling (tab '' lifts P A R))
    from lifts_dense hp ha hc)
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    exact hn (by ext i j; exact h i j)
  obtain ⟨v,hv,hv'⟩ := hull_witness (Regular.var (i,j)) he hij
  obtain ⟨a,_,⟨J,⟨N,hN,hN',rfl⟩,rfl⟩,rfl⟩ := ht hv
  have ha' : a ≠ 0 := by intro hz; subst a; simp at hv'
  have hmem := (Submodule.span ℂ T).smul_mem a⁻¹ (Submodule.subset_span hv)
  rw [inv_smul_smul₀ ha'] at hmem
  exact ⟨T,ht,hs,N,hN,hN',hmem⟩

end Holant.Channel.Register