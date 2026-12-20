import Holant.MachineTerminalMaskValues
import Holant.ResidueTerminalBookLive
import Holant.ScalarEmpiricalResidue

/-! An occupied row of the actual book gives a nonzero coefficient in
the matching canonical mask-frame compression. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array
open Channel.Filtration.Physical
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)

theorem word_in_mask (v : V) (a : W.LabelsAt v) (z : Config (W.Row v a)) (i : I v) :
    P.mask (edge pin v i) ((B.rename ⟨v,i⟩).block (a i)) (B.word v a z i) := by
  refine ⟨(B.rename ⟨v,i⟩).words (a i) (group (W.grids v) a z i),?_⟩
  rfl

/-- A physical row's native product coordinates are exactly the
independently selected mask coordinates at its incidences. -/
def wordMaskEquiv (v : V) (a : W.LabelsAt v) :
    Config (W.Row v a) ≃ ∀ i : I v,
      {x : D // P.mask (edge pin v i) ((B.rename ⟨v,i⟩).block (a i)) x} := by
  apply Equiv.ofBijective (fun z i => ⟨B.word v a z i,B.word_in_mask v a z i⟩)
  constructor
  · intro x y equal
    apply (B.word v a).injective
    funext i
    exact congrArg Subtype.val (congrFun equal i)
  · intro z
    have coordinate (i : I v) : ∃ t : Config ((W.item ⟨v,i⟩).L.T (a i)),
        B.loc ⟨v,i⟩ ⟨a i,t⟩ = (z i).val := by
      obtain ⟨t,eq⟩ := (z i).property
      refine ⟨((B.rename ⟨v,i⟩).words (a i)).symm t,?_⟩
      change P.loc (edge pin v i) ⟨(B.rename ⟨v,i⟩).block (a i),
        (B.rename ⟨v,i⟩).words (a i) (((B.rename ⟨v,i⟩).words (a i)).symm t)⟩ = _
      exact (congrArg (fun t' => P.loc (edge pin v i) ⟨(B.rename ⟨v,i⟩).block (a i),t'⟩)
        (((B.rename ⟨v,i⟩).words (a i)).apply_symm_apply t)).trans eq.symm
    choose t ht using coordinate
    let row : Config (W.Row v a) := (group (W.grids v) a).symm t
    refine ⟨row,funext fun i => Subtype.ext ?_⟩
    change B.loc ⟨v,i⟩ ⟨a i,group (W.grids v) a row i⟩ = (z i).val
    rw [Equiv.apply_symm_apply]
    exact ht i

end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.Physical Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed
local notation "P" => n.placement.plan
local notation "pin" => Many.ends G

/-- A zero physical sector stays zero in the actual integral primal,
including after the fitted toral normalization. -/
theorem actualPrimal_zero_of_ket_zero (v : Fin G.vertices) (a : (W).LabelsAt v)
    (zero : (W).ketAt f v a = 0) (z : Config ((W).Row v a)) :
    n.actualPrimal v ((B).word v a z) = 0 := by
  let _ : CharP k n.p := n.characteristic
  let word := (B).word v a z
  obtain ⟨c,_,phase⟩ := book.scaled v a
  have raw : n.placement.table n.phase v word = 0 := by
    refine ((B).word_all n.scan.adjusted n.phase v a z).trans ?_
    simp [Plan.Viewed.ket,phase,zero]
  have gauged : n.placement.gaugedTable n.gauge n.phase v word = 0 := by
    cases n.gauge with
    | none => exact raw
    | some β => rw [n.placement.gaugedTable_entry,raw,mul_zero]
  apply n.place.A.subtype_injective
  rw [map_zero]
  change complexify n.place n.actualPrimal v word = 0
  rw [n.actualPrimal_factors,show n.fitted.table v word = 0 from gauged,mul_zero]

theorem reduced_actualPrimal_zero_of_ket_zero (v : Fin G.vertices) (a : (W).LabelsAt v)
    (zero : (W).ketAt f v a = 0) (z : Config ((W).Row v a)) :
    Descent.reduce n.place n.actualPrimal v ((B).word v a z) = 0 := by
  change n.place.reduce (n.actualPrimal v ((B).word v a z)) = 0
  rw [book.actualPrimal_zero_of_ket_zero v a zero z,map_zero]

theorem occupied_mask_compressed_nonzero (v : Fin G.vertices) (a : Occupied W f v)
    (choice : ∀ c,(W).J (headAt pin c))
    (matching : ∀ i : ports G v,
      ((B).rename ⟨v,i⟩).block (a.val i) = choice (edge pin v i)) :
    compressActive pin
      (maskInclusion (K := k) (fun c => (P).mask c (choice c)))
      (maskRestriction (K := k) (fun c => (P).mask c (choice c)))
      (Descent.reduce n.place n.actualPrimal) v ≠ 0 := by
  obtain ⟨z,nonzero⟩ := book.occupied_native_nonzero v a
  let digit (i : ports G v) : {x : D // (P).mask (edge pin v i) (choice (edge pin v i)) x} :=
    ⟨(B).word v a.val z i,by rw [← matching i]; exact (B).word_in_mask v a.val z i⟩
  intro zero
  have h := congrFun zero digit
  rw [compressActive_mask] at h
  exact nonzero h

/-- A canonical mask block is live exactly for the corresponding
physical book row. -/
theorem mask_compressed_live_iff (v : Fin G.vertices) (a : (W).LabelsAt v)
    (choice : ∀ c,(W).J (headAt pin c))
    (matching : ∀ i : ports G v,
      ((B).rename ⟨v,i⟩).block (a i) = choice (edge pin v i)) :
    compressActive pin
      (maskInclusion (K := k) (fun c => (P).mask c (choice c)))
      (maskRestriction (K := k) (fun c => (P).mask c (choice c)))
      (Descent.reduce n.place n.actualPrimal) v ≠ 0 ↔ (W).ketAt f v a ≠ 0 := by
  constructor
  · intro live zero
    apply live
    funext digits
    let physicalDigits : ∀ i : ports G v,
        {x : D // (P).mask (edge pin v i) (((B).rename ⟨v,i⟩).block (a i)) x} :=
      fun i => ⟨(digits i).val,by rw [matching]; exact (digits i).property⟩
    let row := ((B).wordMaskEquiv v a).symm physicalDigits
    have word : (B).word v a row = fun i => (digits i).val := by
      funext i
      have h := congrFun (((B).wordMaskEquiv v a).apply_symm_apply physicalDigits) i
      exact congrArg Subtype.val h
    rw [compressActive_mask,← word]
    exact book.reduced_actualPrimal_zero_of_ket_zero v a zero row
  · intro live
    exact book.occupied_mask_compressed_nonzero v ⟨a,live⟩ choice matching

/-- A local row uses independent masks at all physical incidences;
this also covers the two ends of a loop. -/
theorem incidence_mask_live_iff (v : Fin G.vertices) (a : (W).LabelsAt v) :
    incidenceMaskCompress (I := ports G) (K := k) v
      (fun i => (P).mask (edge pin v i) (((B).rename ⟨v,i⟩).block (a i)))
      (Descent.reduce n.place n.actualPrimal v) ≠ 0 ↔ (W).ketAt f v a ≠ 0 := by
  constructor
  · intro live zero
    apply live
    funext digits
    let row := ((B).wordMaskEquiv v a).symm digits
    have word : (B).word v a row = fun i => (digits i).val := by
      funext i
      have h := congrFun (((B).wordMaskEquiv v a).apply_symm_apply digits) i
      exact congrArg Subtype.val h
    rw [incidenceMaskCompress_apply,← word]
    exact book.reduced_actualPrimal_zero_of_ket_zero v a zero row
  · intro live
    obtain ⟨z,nonzero⟩ := book.occupied_native_nonzero v ⟨a,live⟩
    let digits := (B).wordMaskEquiv v a z
    intro zero
    have h := congrFun zero digits
    rw [incidenceMaskCompress_apply] at h
    apply nonzero
    exact h

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
