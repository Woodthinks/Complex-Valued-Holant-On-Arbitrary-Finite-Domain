import Holant.ResidueTerminalBookNorm
import Holant.ScalarCoverProbeIntegral
import Holant.ScalarCoverProbeRestriction

/-! Testing an occupied word only uses the protected norm and
the invariance of its spectator coordinates. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp Oracle.Chart.Weyl Quadratic
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed


variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
local notation "row₁" => (Config ((W).Row v a.val))
local notation "word₁" => ((B).word v a.val)
local notation "ket₁" => (Descent.reduce n.place n.actualPrimal v)

theorem probe_norm :
    n.place.reduce (book.starBookLift v a ⬝ᵥ book.bookLift v a) ≠ 0 := by
  let unit := n.place.unitLift (book.rowNorm_good v a)
  have eq : (book.starBookLift v a ⬝ᵥ book.bookLift v a) = unit.val := by
    apply n.place.A.subtype_injective
    simp only [dotProduct,unit,Place.unitLift_apply,map_sum,map_mul,book.starBookLift_complex,
      book.bookLift_complex,rowNorm]
  rw [eq]
  exact (Units.map n.place.reduce.toMonoidHom unit).ne_zero

theorem probe_spectators (T : Channel.Op row₁) (U : Matrix row₁ row₁ n.place.A) (c : ℂˣ)
    (up : U.map n.place.A.subtype = c.val • T)
    (same : ∀ i j,T i j ≠ 0 → ∀ l,l ∉ (W).retainedAt f v a.val → i l = j l) :
    let M := U.map n.place.reduce
    let r := n.place.reduce ∘ book.bookLift v a
    ProbeRay (ket₁ ∘ word₁) (M *ᵥ (ket₁ ∘ word₁)) ↔ ProbeRay r (M *ᵥ r) := by
  obtain ⟨u,h,formula,retained⟩ := book.native_slot_factors_reduce v a
  let s := fun x : row₁ => u * ∏ l,h l (x l)
  have equal : ∀ i j,U.map n.place.reduce i j ≠ 0 → s i = s j := by
    intro i j entry
    have nz : T i j ≠ 0 := by
      intro gone
      have vanish : U i j = 0 := by
        apply n.place.A.subtype_injective
        change U.map n.place.A.subtype i j = _
        rw [up,Matrix.smul_apply,gone,smul_zero,map_zero]
      apply entry
      exact (congrArg n.place.reduce vanish).trans (map_zero _)
    refine congrArg (u * ·) (Finset.prod_congr rfl fun l _ => ?_)
    by_cases mem : l ∈ (W).retainedAt f v a.val
    · rw [retained l mem,retained l mem]
    · rw [same i j nz l mem]
  have expand : (ket₁ ∘ word₁) = fun x : row₁ =>
      (s x).val * n.place.reduce (book.bookLift v a x) := by
    funext x
    have eq : (∏ i,h i (x i)).val = ∏ i,(h i (x i)).val := map_prod (Units.coeHom k) _ _
    simpa only [s,Units.val_mul,eq,Function.comp_apply] using formula x
  dsimp only
  rw [expand]
  exact ProbeRay.diagonal s _ equal _

theorem probe_expectation (T : Channel.Op row₁) (U V : Matrix row₁ row₁ n.place.A) (c : ℂˣ)
    (undo : V * U = 1) (up : U.map n.place.A.subtype = c.val • T)
    (same : ∀ i j,T i j ≠ 0 → ∀ l,l ∉ (W).retainedAt f v a.val → i l = j l)
    (follow : Follows ((book.table v).g a) (Follows.dualOf ((book.table v).g a)) T) :
    ProbeRay (ket₁ ∘ word₁) (U.map n.place.reduce *ᵥ (ket₁ ∘ word₁)) ↔
      Follows.dualOf ((book.table v).g a) ⬝ᵥ (T *ᵥ (book.table v).g a) ≠ 0 := by
  have ket : n.place.A.subtype ∘ book.bookLift v a = (book.table v).g a :=
    funext (book.bookLift_complex v a)
  have dual : n.place.A.subtype ∘ book.starBookLift v a = star (n.place.A.subtype ∘ book.bookLift v a) := by
    rw [ket]
    exact funext (book.starBookLift_complex v a)
  have test := probe_book_expectation n.place _ _ U V undo (book.probe_norm v a)
    dual c up (by rw [ket]; exact follow)
  rw [ket] at test
  exact (book.probe_spectators v a T U c up same).trans test

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
