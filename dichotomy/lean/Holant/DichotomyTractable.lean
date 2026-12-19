import Holant.HardAlternative
import Holant.MachineLivePortProduct
import Holant.ManyBundlePower

/-! Assembly of the general dichotomy from the two remaining tractable
branch obligations, with the polynomial-time linear programming interface. -/

set_option autoImplicit false
namespace Holant
open Holant.Directed Oracle Oracle.Modular Channel.Filtration

theorem full_of_whole_and_residue (s : LP.Solver)
    (whole : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
      Passes F → Many.Whole F)
    (residue : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
      Passes F → ∃ good : Instance F → ℕ → Prop,
        Sparse good ∧ OnLiveWhen (Integral.model F) good (fun d => ¬d.PortProduct)) :
    FullDichotomy := by
  apply full_iff_easy.mpr
  intro D _ _ _ F h
  obtain ⟨good, hs, ha⟩ := residue D F h
  exact OnLive.easy s ha.onLive_of_nonProduct (whole D F h) hs

theorem full_of_bouquet_hull_and_residue (s : LP.Solver)
    (bouquetHulls : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D],
      Interpolation.hull {T : Four D | PassesBase T} = {T | PassesBase T})
    (residue : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
      Passes F → ∃ good : Instance F → ℕ → Prop,
        Sparse good ∧ OnLiveWhen (Integral.model F) good (fun d => ¬d.PortProduct)) :
    FullDichotomy :=
  full_of_whole_and_residue s (fun D _ _ _ _ => Many.whole_of_directed_of_hull (bouquetHulls D)) residue

end Holant
