import Framework.IndependentContexts

/-! Observation equivalence survives arbitrary repeated tensor products, including zero occurrences. The same argument gives multilinearity in different slots via the context operations. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed
open Spaces

variable {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable (F : Alphabet D) (f g : Table D B)

theorem many (I : Type) [Fintype I] :
    Context F f g (repeatOn I f) (repeatOn I g) := by
  classical
  refine Fintype.induction_empty_option (P := fun U [Fintype U] =>
    Context F f g (repeatOn U f) (repeatOn U g)) ?_ ?_ ?_ I
  · intro I J _ e ih
    let _ := Fintype.ofEquiv J e.symm
    have rep (x : Table D B) :
        (fun z => repeatOn I x (z ∘ Equiv.prodCongr e (Equiv.refl B)))=repeatOn J x := by
      funext z
      exact Equiv.prod_comp e (fun j => x (fun b => z (j,b)))
    rw [← rep f,← rep g]
    exact Context.change _ ih
  · have unit (x : Table D B) : repeatOn PEmpty x=1 := by ext;simp [repeatOn]
    rw [unit,unit];exact Context.given (Spaces.empty _ _)
  · intro I _ ih
    rw [← step f,← step g]
    exact Context.change _ (Context.jointly Context.hole ih)

theorem replicate (I : Type) [Fintype I] [DecidableEq I]
    (u : f ∈ on F B) (v : g ∈ on F B) (h : Seen F f g) :
    Seen F (repeatOn I f) (repeatOn I g) := (proper F _ _ u v h (many F f g I)).2.2

end Holant.Framework.Observed
