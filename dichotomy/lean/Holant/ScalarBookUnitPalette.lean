import Holant.ScalarBookLocal
import Holant.ChannelFlagPhasePalette

/-! The doubled-cover character witnesses give the finite coefficient
palette on each corrected placed local tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Assembly Change Cook.Directed
open Channel.Filtration.Local (Directions UnitPalette coefficientPalette)
open PhaseFlow
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] [DecidableEq V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)

def bookCoefficientPalette {L : Set ℂ} (hL : L.Finite) (r u d : ℕ) : Finset ℂ :=
  coefficientPalette ((finite_localBookPalette (D := D) hL r u d).toFinset) hL.toFinset

omit [DecidableEq V] in
include B in
theorem corrected_book_unitPalette (h : Pauli.Torus.Aligned N.sides pin) (H : Physical S)
    (w z t : ∀ v, Directions (r.localDirections v))
    (hw : W.FullAt (filteredAt r w)) (hz : ∀ v, r.Corrects (w v) (z v))
    (hc : W.CompleteAt (filteredAt r w)) (v : V)
    {k : Type} [Field k] {ν : Descent.Place k}
    {L : Set ℂ} (hL : L.Finite)
    (book : Book F (r.updated (fun v => r.adjust (w v) (z v)) t) L v)
    (phase : Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v → PhaseFlow.Unit ν)
    (hphase : ∀ a, (phase a).read = book.κ a)
    {r₀ u d : ℕ} (hr : Fintype.card (I v) ≤ r₀) (hd : Fintype.card D ≤ d)
    (hu : Fintype.card (Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v) ≤ u)
    (p : I v → D → D) :
    UnitPalette ν (bookCoefficientPalette (D := D) hL r₀ u d) p
      (Many.Local.act pin P.u (N.pad (r.coordinatesAt (fun v => r.adjust (w v) (z v)) t)) v) := by
  let q := fun v => r.adjust (w v) (z v)
  let f := r.updated q t
  let y := Many.Local.act pin P.u (N.pad (r.coordinatesAt q t)) v
  let X := Occupied W f v
  have hJ (i : I v) : Nonempty (W.J ⟨v,i⟩) := by
    rcases isEmpty_or_nonempty (W.J ⟨v,i⟩) with hJ|hJ
    · let _ := hJ
      have hsum : (∑ j, W.E v i j) = 0 := by simp
      rw [(W.item ⟨v,i⟩).panel.total] at hsum
      exact (N.active_ne ⟨v,i⟩ hsum).elim
    · exact hJ
  let label (i : I v) (x : D) : W.J ⟨v,i⟩ :=
    if hx : ∃ a, B.loc ⟨v,i⟩ a = x then hx.choose.1 else @Classical.arbitrary _ (hJ i)
  have hread (a : W.LabelsAt v) (x : Config (W.Row v a)) (i : I v) :
      label i (B.word v a x i) = a i := by
    have hl : ∃ j, B.loc ⟨v,i⟩ j = B.word v a x i := ⟨⟨a i, Slot.Array.group (W.grids v) a x i⟩,rfl⟩
    dsimp only [label]
    rw [dite_eq_left hl]
    exact congrArg Sigma.fst ((B.loc ⟨v,i⟩).injective hl.choose_spec)
  have hlist := B.corrected_book_locally_listed H w z t hw hz hc v book phase hphase hr hd hu
  have hl' : PhaseFlow.Local.Listed
      ((finite_localBookPalette (D := D) hL r₀ u d).toFinset : Set ℂ)
      (fun (e : I v) (a : X) => a.val e) phase := by
    rwa [Set.Finite.coe_toFinset]
  apply Channel.Filtration.Local.UnitPalette.of_characters label hl'
  intro x hx
  obtain ⟨a,j,rfl⟩ := B.covered h (r.coordinatesAt q t) v x hx
  have hentry := B.word_all q t v a j
  have ha : W.ketAt f v a ≠ 0 := by
    intro hzero
    apply hx
    change y (B.word v a j) = 0
    dsimp only [y]
    rw [hentry]
    change (CutProfile.productFrame (rowFrame F v a) *ᵥ W.ketAt f v a) j = 0
    rw [hzero,Matrix.mulVec_zero]
    rfl
  let A₀ : X := ⟨a,ha⟩
  refine ⟨A₀,book.g A₀ j,hL.mem_toFinset.mpr (book.listed A₀ j),hread a j,?_⟩
  exact hentry.trans ((book.form A₀ j).trans (congrArg (· * book.g A₀ j) (hphase A₀).symm))

end Holant.Pauli.Sites.Selection.Plan.Viewed
