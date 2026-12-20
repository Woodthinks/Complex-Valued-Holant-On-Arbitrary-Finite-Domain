import Holant.MachineRegisteredMaskEquations
import Holant.MachineRegisteredMaskProof

/-! The two witness types already contain the implicit arguments of the pullback
lemmas. Read these arguments directly to avoid re-expanding the dependent
matrices during elaboration. The ordinary theorem applications are checked
by the kernel. -/
set_option autoImplicit false

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Lean Meta Elab
open Holant.Oracle.Transfer

private partial def maskHead (term : Expr) : Expr :=
  match term.consumeMData with
  | .letE _ _ v b _ => maskHead (b.instantiate1 v)
  | e => e

private def maskTerm (stx : Syntax) : TermElabM Expr := do
  let e ← Term.elabTermAndSynthesize stx none
  if e.hasMVar || e.hasSorry then throwErrorAt stx "Expected an elaborated argument"
  return e

private def maskParameters (g read : Expr) (letter : Option (Expr × Expr × Expr)) :
    TermElabM (Array Expr) := do
  let gt := maskHead (← instantiateMVars (← inferType g))
  let rt := maskHead (← instantiateMVars (← inferType read))
  unless gt.isAppOfArity ``SlotLift.GaugeAt 16 && rt.isAppOfArity ``SlotLift.NamedAt 20 do
    throwError "Expected GaugeAt and NamedAt witnesses"
  -- GaugeAt orders its parameters as
  -- D C X K fD dD fX fK P Q physical searched actual letter H L.
  -- NamedAt uses D C X Y J K fD fC fX fY fJ fK Q R searched side letter idx φ S.
  -- The target lemma also needs the type A of the source letters and its instances.
  let gs := gt.getAppArgs
  let rs := rt.getAppArgs
  let (axis, instances) := match letter with
    | none => (#[], #[])
    | some (A, f, d) => (#[A], #[f, d])
  return #[gs[0]!] ++ axis ++ #[gs[1]!, gs[2]!, rs[3]!, rs[4]!, gs[3]!,
    gs[4]!, gs[5]!] ++ instances ++ #[rs[7]!, gs[6]!, rs[9]!, rs[10]!, gs[7]!,
    gs[8]!, gs[9]!, rs[13]!, gs[10]!, gs[11]!, gs[12]!, rs[15]!,
    gs[13]!, gs[14]!, gs[15]!, rs[17]!, rs[18]!, rs[19]!]

elab "source_pullback% " g:term:max read:term:max dec:term:max eq:term:max inv:term:max : term => do
  let gauge ← maskTerm g
  let reading ← maskTerm read
  let params ← maskParameters gauge reading none
  let proofs := #[← maskTerm dec, gauge, reading, ← maskTerm eq, ← maskTerm inv]
  return mkAppN (mkConst ``SlotLift.GaugeAt.source_pullback) (params ++ proofs)

elab "target_pullback% " g:term:max read:term:max A:term:max fin:term:max dec:term:max
    eq:term:max align:term:max inv:term:max : term => do
  let gauge ← maskTerm g
  let reading ← maskTerm read
  let params ← maskParameters gauge reading (some (← maskTerm A, ← maskTerm fin, ← maskTerm dec))
  let proofs := #[gauge, reading, ← maskTerm eq, ← maskTerm align, ← maskTerm inv]
  return mkAppN (mkConst ``SlotLift.GaugeAt.target_pullback) (params ++ proofs)

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
