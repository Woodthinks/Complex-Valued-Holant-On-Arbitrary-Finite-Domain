import Framework.PaddedAlphabet
import Framework.SignLoops

/-! Common signed padding for any prescribed list of auxiliary lengths. The graph translations below use only these lengths and their compatibility with the two sides. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Filling
open Plans SignLayer OddLift Structure

open scoped ComplexConjugate
variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (F : Alphabet D) (t : Tags F → ℕ) (e : Index (Option D) R ≃ Q)

abbrev degrees := degree F.degree+t
def menu : Alphabet (Option D) where
  count := Fintype.card (Tags F)
  arity := degrees F t ∘ (order F).symm
  entry i := weights (raw F.table) t ((order F).symm i)
  algebraic _ := OddLift.algebraic _ (raw_algebraic F _)

omit [Fintype D] in
theorem menu_real (h : ∀ i x, conj (F.entry i x)=F.entry i x) (i : Fin (menu F t).count) (x) :
    conj ((menu F t).entry i x)=(menu F t).entry i x := OddLift.real _ (raw_real F h _) _

omit [Fintype D] in
theorem menu_nonzero [Nonempty D] (h : ∀ i, F.entry i≠0) (i : Fin (menu F t).count) :
    (menu F t).entry i≠0 := nonzero _ (present F h _)

abbrev target := alphabet e (menu F t)

theorem preserves_real (h : ∀ i x, conj (F.entry i x)=F.entry i x) (i : Fin (target F t e).count) (x) :
    conj ((target F t e).entry i x)=(target F t e).entry i x := is_real e _ (menu_real F t h) _ _

def signed (i : Tags F) : Tensor Q (degrees F t i) :=
  lift e (weights (raw F.table) t i)

end Holant.Framework.Filling
