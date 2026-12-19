import Holant.ScalarBookRetained
import Holant.ScalarPalette
import Holant.ScalarDeterminantPalette
import Holant.ScalarTypedCycleDet
import Holant.ClassicalToralParallel

/-! A pure factor itself has a finite entry table up to scalar: freeze
every other coordinate in a nonzero book entry and vary the two ends. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Cook.Directed Change Finset
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {L : Set ℂ} {v : V}
  (b : Book F f L v) (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)
  (p : T.ready.LeftOut (W.retainedAt f v a.val))

def sliceRow (z : Config (W.Row v a.val)) :
    Matrix (W.Row v a.val p.val.val.1) (W.Row v a.val p.val.val.2) ℂ :=
  fun i j => b.g a (Function.update (Function.update z p.val.val.1 i) p.val.val.2 j)

theorem sliceRow_listed (z : Config (W.Row v a.val)) (i : W.Row v a.val p.val.val.1)
    (j : W.Row v a.val p.val.val.2) : sliceRow b a T p z i j ∈ L := b.listed a _

theorem sliceRow_proportional (z : Config (W.Row v a.val)) (hz : b.g a z ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ sliceRow b a T p z = c • pureRow a T p := by
  let R := W.compatibleSet f v a.val T.ready
  let val (y : Config (W.Row v a.val)) (l : T.ready.LeftOut (W.retainedAt f v a.val)) :=
    pureRow a T l (y l.val.val.1) (y l.val.val.2)
  let ref : ℂ := ((b.κ a * T.c)⁻¹ * residualRow a T (fun i => z i.val)) *
    ∏ l ∈ univ.erase p, val z l
  have he (y : Config (W.Row v a.val)) :
      b.g a y = (((b.κ a * T.c)⁻¹ * residualRow a T (fun i => y i.val)) *
        ∏ l ∈ univ.erase p, val y l) * val y p := by
    rw [factorization b a T y,← Finset.prod_erase_mul _ _ (mem_univ p),← mul_assoc]
  have hne : ref ≠ 0 := left_ne_zero_of_mul (he z ▸ hz)
  refine ⟨ref,hne,?_⟩
  ext i j
  let y := Function.update (Function.update z p.val.val.1 i) p.val.val.2 j
  have hkeep : (fun k : W.retainedAt f v a.val => y k.val) = fun k : W.retainedAt f v a.val => z k.val := by
    funext k
    have h₁ : k.val ≠ p.val.val.1 := fun e => p.property (e ▸ k.property)
    have h₂ : k.val ≠ p.val.val.2 := fun e => p.property ((R.pairs p.val).mpr (e ▸ k.property))
    simp [y,Function.update_of_ne,h₁,h₂]
  have hp : val y p = pureRow a T p i j := by
    have hd := (T.Q p.val).distinct
    simp [y,val,Function.update_of_ne,hd]
  have hrest : (∏ l ∈ univ.erase p, val y l) = ∏ l ∈ univ.erase p, val z l := by
    refine prod_congr rfl fun l hl => ?_
    have hlp : l ≠ p := ne_of_mem_erase hl
    have hout (s t : Bool) : T.ready.tip l.val s ≠ T.ready.tip p.val t := by
      intro he
      exact hlp (Subtype.ext (T.ready.tips he).1)
    have h₁ : l.val.val.1 ≠ p.val.val.1 := hout false false
    have h₂ : l.val.val.1 ≠ p.val.val.2 := hout false true
    have h₃ : l.val.val.2 ≠ p.val.val.1 := hout true false
    have h₄ : l.val.val.2 ≠ p.val.val.2 := hout true true
    simp [y,val,Function.update_of_ne,h₁,h₂,h₃,h₄]
  change b.g a y = ref * pureRow a T p i j
  rw [he,hkeep,hrest,hp]


open Slot.Toral Oracle.Tour PhaseFlow.Palette
open scoped ComplexOrder

include b in
theorem normalized_pair :
    ∃ (c : ℂ) (U : Matrix (PairLeft a T p) (PairRight a T p) ℂ),
      c ≠ 0 ∧ U = c • pureRow a T p ∧ enumeratedDet U (pair_card a T p) = 1 ∧
        ∀ i j, U i j ∈ detNormalized L (Fintype.card D) := by
  obtain ⟨z,hz⟩ := b.nonzero_row a
  obtain ⟨w,hw,hscale⟩ := b.sliceRow_proportional a T p z hz
  let e := (Fintype.equivFinOfCardEq (rfl : Fintype.card (PairLeft a T p) = _)).symm
  let d := (Fintype.equivFinOfCardEq (pair_card a T p).symm).symm
  let S := (b.sliceRow a T p z).submatrix e d
  have hcard : Fintype.card (PairLeft a T p) ≤ Fintype.card D :=
    (W.item ⟨v,p.val.val.1.1⟩).L.slot_le (a.val p.val.val.1.1) p.val.val.1.2
  have hpos : 0 < Fintype.card (PairLeft a T p) := Fintype.card_pos
  have hS (i j) : S i j ∈ L := b.sliceRow_listed a T p z (e i) (d j)
  have hs : Proportional (b.sliceRow a T p z) := by
    rw [hscale]
    exact Proportional.scale (M := pureRow a T p) (T.proportional p.val) hw
  obtain ⟨u,hu,he,_⟩ := hs
  have hprod : S * Sᴴ = u • 1 := by
    change (b.sliceRow a T p z).submatrix e d * ((b.sliceRow a T p z).submatrix e d)ᴴ = _
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,he]
    exact congrArg (fun Q : Matrix (Fin (Fintype.card (PairLeft a T p))) _ ℂ => u • Q)
      (Matrix.submatrix_one_equiv e)
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at hdet
  have hd₀ : S.det ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne (pow_ne_zero _ hu.ne'))
  obtain ⟨t,ht,hd,hs⟩ := normalize_matrix hpos hcard hS hd₀
  refine ⟨t*w,t • b.sliceRow a T p z,mul_ne_zero ht hw,by rw [hscale,smul_smul],hd,?_⟩
  intro i j
  have hv := hs (e.symm i) (d.symm j)
  change t * b.sliceRow a T p z (e (e.symm i)) (d (d.symm j)) ∈ _ at hv
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hv

theorem normalized_row {k : Type} [Field k] (ν : Descent.Place k)
    (hν : ν.Avoids (protect L)) (hm : ν.Avoids (protect (detNormalized L (Fintype.card D)))) :
    ∃ (s : Slice (W.Row v a.val) (W.retainedAt f v a.val) → ℂ)
      (M : ∀ p : T.ready.LeftOut (W.retainedAt f v a.val), Matrix (PairLeft a T p) (PairRight a T p) ℂ),
      (∀ p, (∃ c : ℂ, c ≠ 0 ∧ M p = c • pureRow a T p) ∧ enumeratedDet (M p) (pair_card a T p) = 1) ∧
      (∀ p i j, M p i j ∈ detNormalized L (Fintype.card D)) ∧
      (∃ c : ℂ, c ≠ 0 ∧ s = c • residualRow a T) ∧
      (∀ x, s x ≠ 0 → ν.A.valuation (s x) = 1 ∧ ν.A.valuation (star (s x)) = 1) ∧
      ∀ y, b.g a y = s (fun i => y i.val) * ∏ p, M p (y p.val.val.1) (y p.val.val.2) := by
  choose c M h₀ hM hd hl using fun p : T.ready.LeftOut (W.retainedAt f v a.val) =>
    b.normalized_pair a T p
  let d := ∏ p, c p
  let s (x : Slice (W.Row v a.val) (W.retainedAt f v a.val)) :=
    ((b.κ a * T.c)⁻¹ * residualRow a T x) * d⁻¹
  have hd₀ : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => h₀ p
  have hs (y : Config (W.Row v a.val)) :
      b.g a y = s (fun i => y i.val) * ∏ p, M p (y p.val.val.1) (y p.val.val.2) := by
    simp_rw [hM, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    change _ = (((b.κ a * T.c)⁻¹ * residualRow a T (fun i => y i.val)) * d⁻¹) *
      (d * ∏ p : T.ready.LeftOut (W.retainedAt f v a.val), pureRow a T p (y p.val.val.1) (y p.val.val.2))
    rw [factorization b a T y, mul_assoc _ d⁻¹,← mul_assoc d⁻¹,inv_mul_cancel₀ hd₀,one_mul]
  have hscalar : ∃ c : ℂ, c ≠ 0 ∧ s = c • residualRow a T := by
    have hT : T.c ≠ 0 := left_ne_zero_of_mul (show T.c * W.ketAt f v a.val T.z ≠ 0 from T.nz)
    refine ⟨(b.κ a * T.c)⁻¹ * d⁻¹,
      mul_ne_zero (inv_ne_zero (mul_ne_zero (b.phase_ne_zero a) hT)) (inv_ne_zero hd₀),?_⟩
    funext x
    change ((b.κ a * T.c)⁻¹ * residualRow a T x) * d⁻¹ =
      ((b.κ a * T.c)⁻¹ * d⁻¹) * residualRow a T x
    exact mul_right_comm _ _ _
  refine ⟨s,M,fun p => ⟨⟨c p,h₀ p,hM p⟩,hd p⟩,hl,hscalar,
    b.retained_units a T ν hν s M ?_ hs,hs⟩
  intro p i j he
  exact ⟨hm _ (Or.inl (hl p i j)) he,
    hm _ (Or.inr (Set.mem_image_of_mem _ (hl p i j))) (star_ne_zero.mpr he)⟩
end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
