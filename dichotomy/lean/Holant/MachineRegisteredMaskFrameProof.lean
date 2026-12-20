import Holant.MachineRegisteredMaskFrames
import Holant.MachineRegisteredMaskProof

/-! Apply the numbered-frame lemmas to an actual slot without synthesizing
its coordinates again. Each application is checked by the kernel. -/
set_option autoImplicit false

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Lean Meta Elab
open Holant.Oracle.Transfer

private partial def frameHead (term : Expr) : Expr :=
  match term.consumeMData with
  | .letE _ _ v b _ => frameHead (b.instantiate1 v)
  | e => e

private def frameArg (stx : Syntax) : TermElabM Expr := do
  let e ← Term.elabTermAndSynthesize stx none
  if e.hasMVar || e.hasSorry then throwErrorAt stx "Expected an elaborated argument"
  return e

private def frameApplication (theoremName : Name) (e a m dec side read same eq : Syntax) :
    TermElabM Expr := do
  let r ← frameArg read
  let w ← frameArg m
  let rr := frameHead (← instantiateMVars (← inferType r))
  let ww := frameHead (← instantiateMVars (← inferType w))
  unless rr.isAppOfArity ``Exists 2 && rr.appArg!.isLambda do
    throwError "Expected an existential scaling witness"
  let hr := frameHead rr.appArg!.bindingBody!
  unless hr.isAppOfArity ``Exists 2 && hr.appArg!.isLambda do
    throwError "Expected a nonvanishing scaling witness"
  let fr := frameHead hr.appArg!.bindingBody!
  unless fr.isAppOfArity ``SlotLift.ReadsFrame 16 && ww.isAppOfArity ``SlotLift 7 do
    throwError "Expected a frame reading and a slot"
  let #[X, A, K, fX, dX, fA, fK, _, Pc, ν, cr, sr, u, g, F, F'] := fr.getAppArgs
    | throwError "Invalid frame shape"
  let #[Y, _, fY, _, W, Z, fZ] := ww.getAppArgs
    | throwError "Invalid slot shape"
  unless cr.isAppOfArity ``SlotLift.rescale 10 && sr.isAppOfArity ``SlotLift.oriented 9 do
    throwError "Expected the physical slot and its oriented representative"
  let c := cr.getAppArgs[7]!
  -- The reading is over the oriented projector. The numbering lemma takes
  -- the projector before orientation and the side as separate arguments.
  let P := sr.getAppArgs[6]!
  let s := sr.getAppArgs[7]!
  let actual := sr.getAppArgs[8]!
  let args := #[X, A, Y, Z, K, fX, dX, fA, fY, ← frameArg dec, fZ, fK, P, s,
    ← frameArg e, ← frameArg a, g, Pc, c, u, W, w, F, F', ν,
    ← frameArg side, actual, r, ← frameArg same, ← frameArg eq]
  if args.any (·.hasLooseBVars) then throwError "Unbound scale in frame reading"
  return mkAppN (mkConst theoremName) args

elab "scaled_numbered_at% " e:term:max a:term:max m:term:max dec:term:max
    side:term:max read:term:max same:term:max eq:term:max : term =>
  frameApplication ``SlotLift.scaled_numbered_at e a m dec side read same eq

elab "scaled_numbered_across% " e:term:max a:term:max m:term:max dec:term:max
    side:term:max read:term:max same:term:max eq:term:max : term =>
  frameApplication ``SlotLift.scaled_numbered_across e a m dec side read same eq

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
