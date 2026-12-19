import Holant.ClassicalRefinement

/-!
# Strict decrease on a position

A proper left support is a physically available isometric restriction
which preserves every column of the tensor. For either kind of refinement,
each exposed tensor factor on every sector has strictly smaller dimension.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder

namespace Assembly

open MatchedSpace Change

variable {C D X Y I : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)} {f : Config B → ℂ}

theorem fixes_columns [Fintype X] [Fintype Y] (R : Matrix X Y ℂ) (M : Op X)
    (h : M * (R * Rᴴ) = R * Rᴴ) : M * R = R := by
  classical
  have hv (v : Y → ℂ) : M *ᵥ R *ᵥ v = R *ᵥ v := by
    have hx : R *ᵥ v ∈ LinearMap.range (R*Rᴴ).mulVecLin := by
      rw [gram_image]
      exact ⟨v,rfl⟩
    obtain ⟨y,hy⟩ := hx
    change (R*Rᴴ) *ᵥ y = _ at hy
    rw [← hy,Matrix.mulVec_mulVec,h]
  ext x y
  have ht := congrFun (hv (Pi.single y 1)) x
  rw [Matrix.mulVec_mulVec] at ht
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using ht

structure Active (P : ∀ i, Placement C D (B i)) (S : Set (Gate A D))
    (f : Config B → ℂ) (j : I) where
  dim : ℕ
  live : 0 < dim
  V : Matrix (B j) (Fin dim) ℂ
  rank : (reduced f (Change.Bundle.one B j)).rank = dim
  iso : Vᴴ * V = 1
  gate : (P j).Allows S (V * Vᴴ)
  restore : ∀ {Y : Type} [Fintype Y] (M : Change.Bundle B ({j}ᶜ) Y),
    (V * Vᴴ) * unfoldAt f (Change.Bundle.one B j) M rfl =
      unfoldAt f (Change.Bundle.one B j) M rfl

theorem Available.active (hf : Available P S f) (hn : NormOne f) (j : I) :
    Nonempty (Active P S f j) := by
  classical
  let L := Change.Bundle.one B j
  obtain ⟨n,F,p,hp⟩ := Frame.spectral_frame (reduced_psd f L) (reduced_trace f L hn)
  have hr : (reduced f L).rank = n := by
    rw [← hp,frame_rank F _ (mass_ne p),Fintype.card_fin]
  have hh : (Matrix.diagonal p.mass).PosDef := by
    rw [← F.compression]
    exact frame_positive F p
  have ht := powerAt_hull (reduced_psd f L) 0
  have he : expand F.columnsMatrix (Matrix.diagonal p.mass) = reduced f L :=
    (F.matrix_diagonal _).trans hp
  rw [powerAt_expand _ hh.posSemidef F.isometry he,powerAt_zero hh,Channel.expand,Matrix.mul_one] at ht
  refine ⟨⟨n,hr ▸ reduced_positive f L hn,F.columnsMatrix,hr,F.isometry,
    allows_powers ((single P j).marginal hf) ht,?_⟩⟩
  intro Y _ M
  apply fixes_columns
  rw [← reduced_eq f L M rfl,← hp,F.projection_fixes]

theorem Refinement.factors (R : Refinement P S f) (i : Fin R.N.n) :
    Fintype.card (R.N.A i) < Fintype.card (B R.j) ∧
    Fintype.card (R.N.B i) < Fintype.card (B R.j) := by
  classical
  have hdim : Fintype.card R.N.AB = Fintype.card (B R.j) :=
    (left_rank R.N).symm.trans (Matrix.rank_of_isUnit _ R.full.isUnit)
  have ha : 0 < Fintype.card (R.N.A i) := Fintype.card_pos_iff.mpr (amplitude_nonempty (R.N.eta i))
  have hb : 0 < Fintype.card (R.N.B i) := Fintype.card_pos_iff.mpr (amplitude_nonempty (R.N.beta i))
  rcases subsingleton_or_nontrivial (Fin R.N.n) with hs|hs
  · obtain ⟨k,hk,hk'⟩ := R.proper.resolve_left (not_nontrivial_iff_subsingleton.mpr hs)
    obtain rfl : k = i := hs.elim k i
    have he : Fintype.card (B R.j) = Fintype.card (R.N.A k) * Fintype.card (R.N.B k) := by
      rw [← hdim,Fintype.card_sigma,single_sum hs k,Fintype.card_prod]
    rw [he]
    exact ⟨(mul_one _).symm.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Fintype.one_lt_card_iff_nontrivial.mpr hk') ha),
      (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right
        (Fintype.one_lt_card_iff_nontrivial.mpr hk) hb)⟩
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨x⟩ := amplitude_nonempty (R.N.eta k)
  obtain ⟨y⟩ := amplitude_nonempty (R.N.beta k)
  have h : Fintype.card (R.N.A i × R.N.B i) < Fintype.card R.N.AB := by
    apply Fintype.card_lt_of_injective_of_notMem (fun p => ⟨i,p⟩) _ (b := ⟨k,x,y⟩)
    · rintro ⟨p,hp⟩
      exact hk (Sigma.mk.inj hp).1.symm
    exact fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
  rw [Fintype.card_prod,hdim] at h
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) h,
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) h⟩

end Assembly

end Holant.Pauli

