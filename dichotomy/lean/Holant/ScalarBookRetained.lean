import Holant.ScalarBookCharacter
import Holant.ChannelFlagSurveyEndpoint

/-! Read the factorization of an occupied book row in its original chosen
frames. A fixed nonzero row gives the unit test for all retained entries. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Cook.Directed Change Finset
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  [DecidableEq D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {L : Set ℂ} {v : V}
  (b : Book F f L v) (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)

abbrev kept := W.retainedAt f v a.val

abbrev residualRow :=
  Ready.Retained.sliceFrame (W.retainedAt f v a.val) (fun i => (rowFrame F v a.val i).val) *ᵥ
    (W.compatibleSet f v a.val T.ready).registered T.Q T.z

abbrev pureRow (p : T.ready.LeftOut (W.retainedAt f v a.val)) :=
  Ready.Retained.moved T.Q (fun i => (rowFrame F v a.val i).val) p.val

omit [DecidableEq D] in
theorem factorization (y : Config (W.Row v a.val)) :
    b.g a y = ((b.κ a * T.c)⁻¹ * residualRow a T (fun i => y i.val)) *
      ∏ p : T.ready.LeftOut (W.retainedAt f v a.val), pureRow a T p (y p.val.val.1) (y p.val.val.2) := by
  have h := (b.form a y).symm.trans
    ((W.compatibleSet f v a.val T.ready).rotated_smul T.Q T.z T.nz
      (fun i => (rowFrame F v a.val i).val) y)
  calc
    _ = (b.κ a)⁻¹ * (b.κ a * b.g a y) := (inv_mul_cancel_left₀ (b.phase_ne_zero a) _).symm
    _ = _ := by rw [h,mul_inv]; ring

omit [DecidableEq D] in
theorem nonzero_row : ∃ y, b.g a y ≠ 0 := by
  by_contra! h
  have hz : ket F f v a.val = 0 := funext fun y => by rw [b.form,h,mul_zero]; rfl
  have hi := kron_iso (fun i => (rowFrame F v a.val i).val)
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (rowFrame F v a.val i).property)
  apply a.property
  have he := congrArg ((CutProfile.productFrame (rowFrame F v a.val))ᴴ *ᵥ ·) hz
  rw [ket,Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.mulVec_zero] at he
  exact he

omit [DecidableEq D] in
theorem retained_units {k : Type} [Field k] (ν : Descent.Place k)
    (hν : ν.Avoids (protect L))
    (s : Slice (W.Row v a.val) (W.retainedAt f v a.val) → ℂ)
    (M : ∀ p : T.ready.LeftOut (W.retainedAt f v a.val),
      Matrix (W.Row v a.val p.val.val.1) (W.Row v a.val p.val.val.2) ℂ)
    (hM : ∀ p i j, M p i j ≠ 0 → ν.A.valuation (M p i j) = 1 ∧ ν.A.valuation (star (M p i j)) = 1)
    (hs : ∀ y, b.g a y = s (fun i => y i.val) * ∏ p, M p (y p.val.val.1) (y p.val.val.2)) :
    ∀ x, s x ≠ 0 → ν.A.valuation (s x) = 1 ∧ ν.A.valuation (star (s x)) = 1 := by
  obtain ⟨z,hz⟩ := b.nonzero_row a
  have hn := right_ne_zero_of_mul (hs z ▸ hz)
  have hp (p : T.ready.LeftOut (W.retainedAt f v a.val)) : M p (z p.val.val.1) (z p.val.val.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hn p (mem_univ _)
  intro x hx
  let y : Config (W.Row v a.val) := fun i =>
    if hi : i ∈ W.retainedAt f v a.val then x ⟨i,hi⟩ else z i
  have hr : (fun i : W.retainedAt f v a.val => y i.val) = x := by
    funext i
    exact dite_eq_left i.property
  have hm (p : T.ready.LeftOut (W.retainedAt f v a.val)) :
      M p (y p.val.val.1) (y p.val.val.2) = M p (z p.val.val.1) (z p.val.val.2) := by
    have hh := (W.compatibleSet f v a.val T.ready).pairs p.val
    simp only [y,dite_eq_right p.property,dite_eq_right (fun h => p.property (hh.mpr h))]
  have he : b.g a y = s x * ∏ p, M p (z p.val.val.1) (z p.val.val.2) := by
    rw [hs,hr]
    simp_rw [hm]
  have hy : b.g a y ≠ 0 := he.trans_ne (mul_ne_zero hx hn)
  constructor
  · have h := hν _ (Or.inl (b.listed a y)) hy
    rwa [he,map_mul,map_prod,Finset.prod_eq_one (fun p _ => (hM _ _ _ (hp p)).1),mul_one] at h
  · have h := hν _ (Or.inr (Set.mem_image_of_mem _ (b.listed a y))) (star_ne_zero.mpr hy)
    rwa [he,star_mul',star_prod,map_mul,map_prod,
      Finset.prod_eq_one (fun p _ => (hM _ _ _ (hp p)).2),mul_one] at h


open scoped ComplexOrder

variable (p : T.ready.LeftOut (W.retainedAt f v a.val))

abbrev PairLeft := W.Row v a.val p.val.val.1
abbrev PairRight := W.Row v a.val p.val.val.2

omit [DecidableEq D] in
theorem pair_card : Fintype.card (PairLeft a T p) = Fintype.card (PairRight a T p) := by
  obtain ⟨c,hc,hL,hR⟩ := T.proportional p.val
  have h := Matrix.trace_mul_comm (pureRow a T p) (pureRow a T p)ᴴ
  rw [hL,hR,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,Matrix.trace_one,
    smul_eq_mul,smul_eq_mul] at h
  exact Nat.cast_injective (mul_left_cancel₀ hc.ne' h)

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
