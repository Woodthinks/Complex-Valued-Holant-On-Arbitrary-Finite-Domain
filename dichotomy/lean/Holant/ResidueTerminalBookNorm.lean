import Holant.ScalarBookedData
import Holant.ScalarBookNormMenu
import Holant.ScalarBookRetained
import Holant.ResidueNativeBookFactors

/-! Every occupied local book row has a nonzero squared norm at the
same place as the terminal computation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

def rowNorm (v : Fin G.vertices) (a : Occupied W f v) : ℂ :=
  ∑ x : Config ((W).Row v a.val),star ((book.table v).g a x) * (book.table v).g a x

theorem rowNorm_ne_zero (v : Fin G.vertices) (a : Occupied W f v) : book.rowNorm v a ≠ 0 := by
  obtain ⟨x,hx⟩ := (book.table v).nonzero_row a
  have pos : 0 < ∑ z : Config ((W).Row v a.val),Complex.normSq ((book.table v).g a z) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨x,Finset.mem_univ _,Complex.normSq_pos.mpr hx⟩
  have eq : book.rowNorm v a =
      ((∑ z : Config ((W).Row v a.val),Complex.normSq ((book.table v).g a z) : ℝ) : ℂ) := by
    simp [rowNorm,Complex.normSq_eq_conj_mul_self]
  rw [eq,Complex.ofReal_ne_zero]
  exact pos.ne'

theorem rowNorm_good (v : Fin G.vertices) (a : Occupied W f v) : Good n.place (book.rowNorm v a) := by
  have size : Fintype.card (Config ((W).Row v a.val)) ≤ Fintype.card D ^ b := by
    have injective := Fintype.card_le_of_injective ((B).word v a.val) ((B).word v a.val).injective
    have ports : Fintype.card (ports G v → D) ≤ Fintype.card D ^ b := by
      rw [Fintype.card_fun]
      exact Nat.pow_le_pow_right Fintype.card_pos (n.scan.arity v)
    exact injective.trans ports
  have listed (z : Config ((W).Row v a.val)) :
      (book.table v).g a z ∈ (bookEntries_finite D b M J).toFinset := by
    simpa using (book.table v).listed a z
  have menu : book.rowNorm v a ∈
      boundedNormMenu (bookEntries_finite D b M J).toFinset (Fintype.card D ^ b) := by
    exact boundedNormMenu_mem _ _ (fun z => (book.table v).g a z) listed size
  apply n.conditions.extraUnits _ ?_ (book.rowNorm_ne_zero v a)
  exact Or.inr (Or.inr (Or.inl menu))

theorem conjugate_coefficient_good (v : Fin G.vertices) (a : Occupied W f v)
    (z : Config ((W).Row v a.val)) (live : (book.table v).g a z ≠ 0) :
    Good n.place (star ((book.table v).g a z)) := by
  have entryOK : star ((book.table v).g a z) ∈ protect (bookEntries D b M J) :=
    Or.inr ⟨(book.table v).g a z,(book.table v).listed a z,rfl⟩
  apply n.conditions.extraUnits _ ?_ (star_ne_zero.mpr live)
  exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl entryOK))))

def starBookLift (v : Fin G.vertices) (a : Occupied W f v)
    (z : Config ((W).Row v a.val)) : n.place.A :=
  if h : (book.table v).g a z = 0 then 0 else
    (n.place.unitLift (book.conjugate_coefficient_good v a z h)).val

theorem starBookLift_complex (v : Fin G.vertices) (a : Occupied W f v)
    (z : Config ((W).Row v a.val)) :
    n.place.A.subtype (book.starBookLift v a z) = star ((book.table v).g a z) := by
  by_cases h : (book.table v).g a z = 0
  · simp [starBookLift,h]
  · rw [starBookLift,dite_eq_right h,Place.unitLift_apply]

theorem starBookLift_reduce_ne_zero (v : Fin G.vertices) (a : Occupied W f v)
    (z : Config ((W).Row v a.val)) :
    n.place.reduce (book.starBookLift v a z) ≠ 0 ↔ (book.table v).g a z ≠ 0 := by
  by_cases h : (book.table v).g a z = 0
  · simp [starBookLift,h]
  · let unit : n.place.Aˣ := n.place.unitLift (book.conjugate_coefficient_good v a z h)
    have nz : n.place.reduce unit.val ≠ 0 := (Units.map n.place.reduce.toMonoidHom unit).ne_zero
    rw [starBookLift,dite_eq_right h]
    exact iff_of_true nz h

/-- The actual native primal has an integral dual obtained by undoing
its toral units and conjugating the original book coefficients. Their
pairing is the entryOK book-row norm. -/
theorem native_primal_dual (v : Fin G.vertices) (a : Occupied W f v) :
    ∃ dual : Config ((W).Row v a.val) → n.place.A,
      (∃ (c : n.place.Aˣ) (h : ∀ i,(W).Row v a.val i → n.place.Aˣ),
        (∀ z,n.actualPrimal v ((B).word v a.val z) =
          (c * ∏ i,h i (z i)).val * book.bookLift v a z) ∧
        ∀ z,dual z = ((c * ∏ i,h i (z i))⁻¹).val * book.starBookLift v a z) ∧
      n.place.A.subtype (∑ z,n.actualPrimal v ((B).word v a.val z) * dual z) = book.rowNorm v a ∧
      n.place.reduce (∑ z,n.actualPrimal v ((B).word v a.val z) * dual z) ≠ 0 := by
  obtain ⟨c,h,factor,_⟩ := book.native_slot_factors v a
  let unit (z : Config ((W).Row v a.val)) := c * ∏ i,h i (z i)
  let dual (z : Config ((W).Row v a.val)) := ((unit z)⁻¹).val * book.starBookLift v a z
  have primal (z : Config ((W).Row v a.val)) :
      n.actualPrimal v ((B).word v a.val z) = (unit z).val * book.bookLift v a z := by
    apply n.place.A.subtype_injective
    rw [map_mul,book.bookLift_complex]
    have val : (∏ i,h i (z i)).val = ∏ i,(h i (z i)).val := map_prod (Units.coeHom n.place.A) _ _
    rw [show unit z = c * ∏ i,h i (z i) from rfl,Units.val_mul,val,map_mul,map_prod]
    exact factor z
  have paired (z : Config ((W).Row v a.val)) :
      n.actualPrimal v ((B).word v a.val z) * dual z =
        book.bookLift v a z * book.starBookLift v a z := by
    rw [primal,show dual z = ((unit z)⁻¹).val * book.starBookLift v a z from rfl]
    have cancel : (unit z).val * ((unit z)⁻¹).val = 1 := (unit z).val_inv
    calc
      _ = ((unit z).val * ((unit z)⁻¹).val) *
          (book.bookLift v a z * book.starBookLift v a z) := by ring
      _ = _ := by rw [cancel,one_mul]
  have source : n.place.A.subtype (∑ z,n.actualPrimal v ((B).word v a.val z) * dual z) =
      book.rowNorm v a := by
    simp only [paired,map_sum,map_mul,book.bookLift_complex,book.starBookLift_complex,rowNorm]
    apply Finset.sum_congr rfl
    intro z _
    exact mul_comm _ _
  have eq : (∑ z,n.actualPrimal v ((B).word v a.val z) * dual z) =
      (n.place.unitLift (book.rowNorm_good v a)).val := by
    apply n.place.A.subtype_injective
    rw [source,Place.unitLift_apply]
  have nonzero := (Units.map n.place.reduce.toMonoidHom (n.place.unitLift (book.rowNorm_good v a))).ne_zero
  exact ⟨dual,⟨c,h,primal,fun _ => rfl⟩,source,by rw [eq]; exact nonzero⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
