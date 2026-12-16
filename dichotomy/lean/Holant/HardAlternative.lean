import Holant.AlgebraicMinimum
import Holant.ChannelTestChoi
import Holant.SpecializationDefect
import Holant.PlacementChannel

/-!
# Hardness on the covers of every failing gadget

All the existential choices in the failure are fixed before the input
to the counting reduction is given. Only the two sheet permutations
depend on that input. The oracle answers in the number field of the
original alphabet, in its original incidence encoding.
-/
set_option autoImplicit false
noncomputable section

namespace Holant
open Holant.Directed Encoding Oracle
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

/-- Each individual failure gives a hard restriction on precisely that base. -/
theorem hard_on_covers (G : Gadget F) (hf : ¬ PassesBase G.eval) : HardRestriction G := by
  classical
  obtain ⟨T,ht,hb,ha,_⟩ := Specialization.gadget_minimum G
  rw [passes_iff_at ht hb,not_or] at hf
  have hn := hf.2
  unfold Ordinary at hn
  push Not at hn
  obtain ⟨a,b,c,g,K,X,Y,fk,fx,fy,u,v,w,h⟩ := hn
  obtain ⟨d,hd⟩ := Specialization.algebraic_defect (algebraic_output g u v w ha) h
  obtain ⟨P,Q,hv⟩ := Channel.test_choi hb g u v w
  exact Cook.Directed.Placement.cover_channel G ht hb ha d hd hv

/-- A reduction to the cover values of any balanced choice. -/
theorem local_hardness (F : Alphabet D) : ProofData.LocalHardness F := by
  intro G U hu hb hn ho v
  have h := hard_on_covers G fun hp => ho (hp U hu hb hn)
  rw [funext (ProofData.orbit_target G U hu)]
  exact h.2 _ ⟨v,fun _ => rfl⟩

/-- The unrestricted hard alternative, including the single-base assertion. -/
theorem hard_alternative (hf : ¬ Passes F) :
    Difficult F ∧ ∃ G : Gadget F, ¬ PassesBase G.eval ∧ HardRestriction G :=
  ProofData.hard_of_failure (local_hardness F) hf

theorem dichotomy_iff_easy (F : Alphabet D) : DichotomyFor F ↔ (Passes F → Easy F) :=
  ⟨fun h => h.1,fun h => ⟨h,hard_alternative⟩⟩

theorem full_iff_easy : FullDichotomy ↔
    ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D), Passes F → Easy F :=
  ⟨fun h D _ _ _ F => (h D F).1,fun e D _ _ _ F => (dichotomy_iff_easy F).mpr (e D F)⟩

end Holant
