import Holant.ResidueNativeBookFactors

/-! The final integral primal has the original book coefficients up
to one scalar when the retained spins vary and the other spins stay
fixed. The toral normalization therefore preserves the registered
coefficient read on every pure retained visit. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook

open Matrix Channel Channel.Filtration Descent Many.Restart Pauli Change
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open Channel.Filtration.Physical (kind)
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

theorem actualPrimal_on_retained_slice (v : Fin G.vertices)
    (a : Occupied n.scan.Selection (n.scan.r.updated n.scan.adjusted book.original) v)
    (base : Config (n.scan.Selection.Row v a.val)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : Config (n.scan.Selection.Row v a.val),
      (∀ i, i ∉ n.scan.Selection.retainedAt (n.scan.r.updated n.scan.adjusted book.original) v a.val → x i = base i) →
        complexify n.place n.actualPrimal v (n.placement.viewed.word v a.val x) = c * (book.table v).g a x := by
  obtain ⟨c,h,factor,trivial⟩ := book.native_slot_factors v a
  have nz (u : n.place.Aˣ) : n.place.A.subtype u.val ≠ 0 :=
    (u.isUnit.map n.place.A.subtype).ne_zero
  refine ⟨n.place.A.subtype c.val * ∏ i,n.place.A.subtype (h i (base i)).val,
    mul_ne_zero (nz c) (Finset.prod_ne_zero_iff.mpr (fun _ _ => nz _)),?_⟩
  intro x fixed
  refine (factor x).trans ?_
  have same (i : n.scan.Selection.Positions v) : h i (x i) = h i (base i) := by
    by_cases hit : i ∈ n.scan.Selection.retainedAt (n.scan.r.updated n.scan.adjusted book.original) v a.val
    · exact (trivial i hit _).trans (trivial i hit _).symm
    · exact congrArg (h i) (fixed i hit)
  exact congrArg (fun z => (n.place.A.subtype c.val * z) * (book.table v).g a x)
    (Finset.prod_congr rfl (fun i _ => congrArg (fun u : n.place.Aˣ => n.place.A.subtype u.val) (same i)))

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
