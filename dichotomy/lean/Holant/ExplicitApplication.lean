import Lean

/-! Apply a dependent function to already specified terms. In large coordinate
calculations, using the expected type of each argument during elaboration can
repeatedly unfold the same table. Here the arguments are elaborated separately
and the resulting ordinary application is checked by the kernel. -/

set_option autoImplicit false
namespace Holant
open Lean Meta Elab

private def explicitApplicationTerm (stx : Syntax) : TermElabM Expr := do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize stx none)
  if e.hasMVar || e.hasSorry then
    throwErrorAt stx "Expected a fully elaborated term"
  return e

/-- `apply_raw% f x y` builds the ordinary application of `f` to `x` and `y`.
The head and arguments must each elaborate independently. Supply any implicit
or instance parameters left after the head as ordinary arguments in binder
order. Parenthesize a compound argument or a partially applied head. -/
elab "apply_raw% " fn:term:max args:term:max+ : term => do
  let f ← explicitApplicationTerm fn
  let mut xs := #[]
  for arg in args do
    xs := xs.push (← explicitApplicationTerm arg)
  return mkAppN f xs

end Holant
