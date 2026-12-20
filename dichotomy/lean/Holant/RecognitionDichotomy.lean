import Holant.RecognitionFormat
import Holant.HardAlternative

/-! A polynomial-time decision machine with a fixed hard restriction
on every negative instance. The language is an input to this machine.
The graph evaluating that language is an input to a different machine. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Oracle.Recognition
open _root_.Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)

def report {n : ℕ} : Option (Fin n) → Word
  | none => [false]
  | some i => true :: Encoding.unary i.val

theorem report_injective (n : ℕ) : Function.Injective (report (n := n)) := by
  rintro (_|i) (_|j) e
  · rfl
  · cases e
  · cases e
  · exact congrArg some (Fin.ext (Encoding.unary_eq.mp (List.cons.inj e).2))

/-- One list and decision machine for the format. In particular
the extension degree and the table entries are allowed to vary. -/
def Recognized (F : Alphabet D) : Prop :=
  ∃ (n : ℕ) (g : Fin n → Gadget F) (r : Input F → Option (Fin n)),
    InFP Input.word (fun a => report (r a)) ∧
    ∀ a, (r a = none ↔ Passes a.language) ∧
      (r a = none → Easy a.language) ∧
      ∀ i, r a = some i → ¬Passes a.language ∧ Difficult a.language ∧
        ¬ PassesBase (a.gadget (g i)).eval ∧ HardRestriction (a.gadget (g i))

theorem recognized (full : FullDichotomy) : Recognized F := by
  obtain ⟨n,g,r,decision,correct⟩ := classify F
  refine ⟨n,g,r,(decision.output report).inFP trivial,fun a =>
    ⟨(correct a).1,fun e => (full D a.language).1 ((correct a).1.mp e),?_⟩⟩
  intro i hi
  have bad := (correct a).2 i hi
  have hard := hard_on_covers (a.gadget (g i)) bad
  exact ⟨fun h => bad (h _),restriction_hard hard,bad,hard⟩

end Holant.Oracle.Recognition
