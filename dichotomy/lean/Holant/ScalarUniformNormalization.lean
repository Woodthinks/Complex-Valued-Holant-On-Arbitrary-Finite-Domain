import Holant.ScalarBookedData
import Holant.ChannelFlagPhaseFreeCoverUnits

/-! Actual cover contractions supply the unit tests required by the
uniform normal form. The exclusion set depends only on the alphabet
format and the selected finite menus. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section
namespace Holant.Oracle.Modular.UniformNormalMenus
open Matrix Pauli Channel.Filtration Descent Many.Restart
open Pauli.Sites.Selection.Plan.Viewed Oracle.Chart.Weyl
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem exists_uniform_cover_data_with_charts (F : Alphabet D) :
    ∃ (b n : ℕ) (M J R : FiniteForm.Menu) (hn : 0 < n),
      (∀ i : F.Label,F.degree i ≤ b) ∧ BookFrames F b n M J ∧
        BookCovers F b n M J (coverExclusions D b M J R hn) ∧
        EmpiricalScan.RegisteredChartMenu D M R := by
  obtain ⟨b,hb⟩ := exists_format_arity_bound F
  obtain ⟨M,J,n,hn,hframes⟩ := EmpiricalScan.uniform_book_frames D
  let R := EmpiricalScan.canonicalRegisteredChartMenu D M
  have hR : EmpiricalScan.RegisteredChartMenu D M R :=
    EmpiricalScan.canonicalRegisteredChartMenu_spec D M
  refine ⟨b,n,M,J,R,hn,hb,?_ ,?_,hR⟩
  · intro G k _ v X d s
    exact hframes s
  · intro G p hp k _ _ _ v hv avoid hcard X d s P t hperiod _ book
    apply P.unitCover_of_paired_view t book
    intro B hB
    let P' : s.Placed M := { P with viewed := B }
    change P'.UnitCover t book
    intro Ω _ _ _ edge x hx _ hne
    obtain ⟨A,hA⟩ := hR P'
    have navail := (s.flat t).available
    exact (P'.phaseFree_cover_unit edge x hx navail book hB (s.phased_complete t)
      (s.normalized P'.reads t) A hA
      (fun z hz => avoid z (.inl (.inr hz))) hcard hn hperiod
      (fun z hz => avoid z (.inl (.inl hz))) hne).1

theorem exists_uniform_cover_data (F : Alphabet D) :
    ∃ (b n : ℕ) (M J R : FiniteForm.Menu) (hn : 0 < n),
      (∀ i : F.Label,F.degree i ≤ b) ∧ BookFrames F b n M J ∧
        BookCovers F b n M J (coverExclusions D b M J R hn) := by
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers,_⟩ := exists_uniform_cover_data_with_charts F
  exact ⟨b,n,M,J,R,hn,hb,frames,covers⟩

theorem exists_uniform_normalization (F : Alphabet D) :
    ∃ (b n : ℕ) (M J R : FiniteForm.Menu) (hn : 0 < n),
      Nonempty (UniformNormalMenus F (fun G _k [_] y => Nonempty
        (EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
          (bookExclusions D b M J (coverExclusions D b M J R hn)) y))) := by
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers⟩ := exists_uniform_cover_data F
  exact ⟨b,n,M,J,R,hn,of_book_covers hb hn (finite_coverExclusions D b M J R hn) frames covers⟩

theorem exists_uniform_ordered_normalization (F : Alphabet D) :
    ∃ (b n : ℕ) (M J R : FiniteForm.Menu) (hn : 0 < n),
      Nonempty (UniformNormalMenus F (fun G _k [_] y =>
        ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
          (bookExclusions D b M J (coverExclusions D b M J R hn)) y,
          m.Ordered (graphScanPriority G b (Fintype.card D))
            (graphScanPriority_earlier G b (Fintype.card D)))) := by
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers⟩ := exists_uniform_cover_data F
  exact ⟨b,n,M,J,R,hn,of_ordered_book_covers hb hn (finite_coverExclusions D b M J R hn) frames covers⟩

end Holant.Oracle.Modular.UniformNormalMenus
