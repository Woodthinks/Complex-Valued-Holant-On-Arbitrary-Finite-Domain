import Holant.ScalarEmpiricalNormal
import Holant.ScalarEmpiricalBooks
import Holant.ChannelFlagUniformModel

/-! Fix the shape of the coefficient palette and the excluded complex
values before constructing the menu for any individual graph. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section
namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Descent Many.Restart Pauli
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

abbrev bookEntries (D : Type) [Fintype D] (b : ℕ) (M J : FiniteForm.Menu) : Set ℂ :=
  sectorList M J (spectra D b) (Sites.budget (Fintype.card D) b)

theorem bookEntries_finite (D : Type) [Fintype D] (b : ℕ) (M J : FiniteForm.Menu) :
    (bookEntries D b M J).Finite := finite_sectorList M J (spectra_finite b) _

abbrev bookPalette (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (b : ℕ) (M J : FiniteForm.Menu) : Finset ℂ :=
  bookCoefficientPalette (D := D) (bookEntries_finite D b M J) b ((Fintype.card D+1)^b) (Fintype.card D)

abbrev bookExclusions (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (b : ℕ) (M J : FiniteForm.Menu)
    (E : Set ℂ) : Set ℂ :=
  (bookEntries D b M J ∪ localBookPalette (D := D) (bookEntries D b M J) b
    ((Fintype.card D+1)^b) (Fintype.card D)) ∪ E

theorem bookExclusions_finite (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (b : ℕ) (M J : FiniteForm.Menu)
    {E : Set ℂ} (hE : E.Finite) : (bookExclusions D b M J E).Finite :=
  ((bookEntries_finite D b M J).union
    (finite_localBookPalette (D := D) (bookEntries_finite D b M J) _ _ _)).union hE

abbrev BookFrames (F : Alphabet D) (b n : ℕ) (M J : FiniteForm.Menu) :=
    ∀ (G : Instance F) {k : Type} [Field k] {v : Place k}
      {X : Physical.Input v.A D (ports G)} {d : Data v (Many.ends G) X} (s : EmpiricalScan d b),
      ∃ (P : EmpiricalScan.Placed s M) (t : ∀ u,Local.Directions (s.r.localDirections u)),
        s.Selection.Period (s.r.updated s.adjusted t) n ∧
        Selected P.charts P.slots (s.r.updated s.adjusted t) J

abbrev BookCovers (F : Alphabet D) (b n : ℕ) (M J : FiniteForm.Menu) (E : Set ℂ) :=
    ∀ (G : Instance F) {p : ℕ},p.Prime → ∀ {k : Type} [Field k] [IsAlgClosed k]
      [CharP k p] (v : Place k),v.Rational p → v.Avoids E →
      (∀ i : ℕ,0 < i → i ≤ Fintype.card D → (i : k) ≠ 0) →
      ∀ {X : Physical.Input v.A D (ports G)} {d : Data v (Many.ends G) X} {s : EmpiricalScan d b}
        (P : EmpiricalScan.Placed s M) (t : ∀ u,Local.Directions (s.r.localDirections u)),
        s.Selection.Period (s.r.updated s.adjusted t) n →
        Selected P.charts P.slots (s.r.updated s.adjusted t) J →
        ∀ book : ∀ w,Plan.Viewed.Book P.slots (s.r.updated s.adjusted t) (bookEntries D b M J) w,
          P.UnitCover t book

theorem book_cover_gauge {b n : ℕ} (hn : 0 < n) {M J : FiniteForm.Menu} {E : Set ℂ}
    (frames : BookFrames F b n M J) (covers : BookCovers F b n M J E)
    (G : Instance F) {p : ℕ} {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) {v : Place k} (hv : v.Rational p)
    (hcond : MenuPrimeConditions D b (bookPalette D b M J) (bookExclusions D b M J E) hn v p)
    {X : Physical.Input v.A D (ports G)} {d : Data v (Many.ends G) X} (s : EmpiricalScan d b)
    (hnull : ∀ t u, IsEmpty (ports G u) → s.r.updated s.adjusted t u = 1) :
    ∃ (P : EmpiricalScan.Placed s M) (a : EmpiricalScan.Placed.BlockAngles (s := s))
      (t : ∀ u,Local.Directions (s.r.localDirections u)),
      s.Selection.Period (s.r.updated s.adjusted t) n ∧
      ∀ w, Local.UnitPalette v (bookPalette D b M J) (s.r.labelsAt (Many.ends G) w)
        (P.gaugedTable (some a) t w) := by
  obtain ⟨P,t,hperiod,hsel⟩ := frames G s
  obtain ⟨book⟩ := P.empirical_books t hsel
  have hcard (i : ℕ) (hi : 0 < i) (hiD : i ≤ Fintype.card D) : (i : k) ≠ 0 := by
    intro hz
    have hle := Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff k p i).mp hz)
    exact (not_lt_of_ge hle) (hiD.trans_lt ((le_max_left _ _).trans_lt hcond.bound))
  have hunit := covers G hp v hv (fun x hx => hcond.extraUnits x (.inr hx)) hcard P t hperiod hsel book
  obtain ⟨a,t',hperiod',hpalette⟩ := P.gauged_phase_palette hp hv t
    (hnull t) hperiod (bookEntries_finite D b M J)
    (fun x hx => hcond.extraUnits x (.inl (.inl hx))) book
    (P.book_factor hp hv t (hnull t) (fun x hx => hcond.extraUnits x (.inl (.inl hx))) book hunit)
    (fun x hx => hcond.extraUnits x (.inl (.inr hx)))
  exact ⟨P,a,t',hperiod',hpalette⟩

theorem of_book_covers {b n : ℕ} (hb : ∀ i : F.Label,F.degree i ≤ b) (hn : 0 < n)
    {M J : FiniteForm.Menu} {E : Set ℂ} (hE : E.Finite)
    (frames : BookFrames F b n M J) (covers : BookCovers F b n M J E) :
    Nonempty (UniformNormalMenus F (fun G _k [_] y => Nonempty
      (EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y))) := by
  apply from_gauged_empirical (r := n) hb (bookExclusions_finite D b M J hE)
  intro G _ p hp k _ _ _ v hv cond X d s hnull
  obtain ⟨P,a,t,hperiod,hpalette⟩ := book_cover_gauge hn frames covers G hp hv (cond hn le_rfl) s hnull
  exact ⟨P,a,t,n,hn,le_rfl,hperiod,hpalette⟩

end Holant.Oracle.Modular.UniformNormalMenus
