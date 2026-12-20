import Compatibility.LinearProgramming.Flag
import Holant.BouquetPassingHull
import Holant.DichotomyTractable
import Holant.MachineNormalMenus

/-! The supplied LP solver and exact reconstruction consume uniform normal
menus and a routed evaluator for the computed live closed tables. -/

set_option autoImplicit false

namespace Holant.Compatibility

open Channel.Filtration Oracle.Modular

theorem full_of_normal_menus_and_live_evaluator
    (normal : (D : Type) → [Fintype D] → [DecidableEq D] → [Nonempty D] →
      (F : Alphabet D) → (G : Instance F) → (k : Type) → [Field k] →
        Physical.Input k D (ports G) → Prop)
    (menus : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
      Directed.Passes F → Nonempty (UniformNormalMenus F (normal D F)))
    (evaluate : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
      Directed.Passes F →
        OnLiveWhen (Integral.model F) (NormalizesLive (Integral.model F) (normal D F))
          (fun d => ¬d.PortProduct)) :
    FullDichotomy := by
  apply full_of_whole_and_residue solver (fun _ _ _ _ _ => Many.whole_of_directed)
  intro D _ _ _ F hF
  obtain ⟨M⟩ := menus D F hF
  exact ⟨_, M.sparse _ (Many.whole_of_directed hF), evaluate D F hF⟩

end Holant.Compatibility
