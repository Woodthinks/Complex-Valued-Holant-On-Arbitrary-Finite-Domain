import Holant.ResidueTerminalBookBlock
import Holant.ResidueTerminalMaskBook

/-! The native factorization covers every coordinate of the mask-frame
compression at the actual occupied vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.Physical Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed
local notation "P" => n.placement.plan
local notation "pin" => Many.ends G

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (choice : ∀ c,(n.scan.Selection).J (headAt (Many.ends G) c))
  (matching : ∀ i : ports G v,
    ((n.placement.viewed).rename ⟨v,i⟩).block (a.val i) = choice (edge (Many.ends G) v i))

include book in
def matchingMaskWord : Config ((W).Row v a.val) ≃ ∀ i : ports G v,
    {x : D // (P).mask (edge pin v i) (choice (edge pin v i)) x} :=
  ((B).wordMaskEquiv v a.val).trans (Equiv.piCongrRight (fun i =>
    Equiv.cast (congrArg (fun j => {x : D // (P).mask (edge pin v i) j x}) (matching i))))

private theorem mask_transport {I A : Type} (m : I → A → Prop)
    {i j : I} (e : i = j) (x : {u : A // m i u}) :
    (Equiv.cast (congrArg (fun k => {u : A // m k u}) e) x).val = x.val := by
  subst j
  rfl

theorem matchingMaskWord_val (z : Config ((W).Row v a.val)) (i : ports G v) :
    (book.matchingMaskWord v a choice matching z i).val = (B).word v a.val z i := by
  exact mask_transport ((P).mask (edge pin v i)) (matching i) ((B).wordMaskEquiv v a.val z i)

set_option maxHeartbeats 1500000 in
theorem mask_native_factorization :
    ∃ (c : kˣ)
      (reg : Slice ((W).Row v a.val) ((W).retainedAt f v a.val) → n.place.A)
      (pair : ∀ p : T.ready.LeftOut ((W).retainedAt f v a.val),
        Matrix ((W).Row v a.val p.val.val.1) ((W).Row v a.val p.val.val.2) k),
      (∀ z : Config ((W).Row v a.val),
        compressActive pin
          (maskInclusion (K := k) (fun c => (P).mask c (choice c)))
          (maskRestriction (K := k) (fun c => (P).mask c (choice c)))
          (Descent.reduce n.place n.actualPrimal) v (book.matchingMaskWord v a choice matching z) =
            (c : k) * (n.place.reduce (reg (fun i => z i.val)) *
              ∏ p,pair p (z p.val.val.1) (z p.val.val.2))) ∧
      (∃ t : ℂ,t ≠ 0 ∧ n.place.A.subtype ∘ reg = t • Book.residualRow a T) ∧
      ∀ p,pair p ≠ 0 := by
  refine (book.native_block_factorization v a T).elim fun c hc =>
    hc.elim fun reg hr => hr.elim fun pair cert => ⟨c,reg,pair,?_,cert.2⟩
  intro z
  have word := funext (book.matchingMaskWord_val v a choice matching z)
  exact (compressActive_mask pin (fun c => (P).mask c (choice c))
    (Descent.reduce n.place n.actualPrimal) v (book.matchingMaskWord v a choice matching z)).trans
      ((congrArg (Descent.reduce n.place n.actualPrimal v) word).trans (cert.1 z))

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
