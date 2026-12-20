import Holant.ResidueNativePrimalFactors

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open Channel.Filtration.ReplayOp Change Slot.Array
open Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

theorem native_ratio_factors {ν : Place k} {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Type} (z : (∀ i,A i) → ℂ) (unit : ∀ x,Good ν (z x))
    (c : ℂ) (F : ∀ i,A i → ℂ) (live : ∀ i t,F i t ≠ 0) (eq : ∀ x,z x = c * ∏ i,F i (x i))
    (ref : ∀ i,A i) :
    ∃ (g : ν.Aˣ) (h : ∀ i,A i → ν.Aˣ),
      (∀ x,ν.A.subtype g.val * ∏ i,ν.A.subtype (h i (x i)).val = z x) ∧
      (∀ i u,ν.A.subtype (h i u).val = F i u / F i (ref i)) ∧
      ∀ i, (∀ u,z (Function.update ref i u) = z ref) → ∀ u,h i u = 1 := by
  let g := ν.unitLift (unit ref)
  let h (i : I) (u : A i) := ν.unitLift ((unit (Function.update ref i u)).mul (unit ref).inv)
  have ratio (i : I) (u : A i) :
      z (Function.update ref i u) * (z ref)⁻¹ = F i u / F i (ref i) := by
    rw [← div_eq_mul_inv]
    apply (div_eq_div_iff (unit ref).ne (live _ _)).mpr
    rw [eq,eq,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul (s := Finset.univ) («f» := fun j => F j (ref j)) (Finset.mem_univ i)]
    have others : (∏ j ∈ Finset.univ.erase i, F j (Function.update ref i u j)) =
        ∏ j ∈ Finset.univ.erase i, F j (ref j) := by
      exact Finset.prod_congr rfl (fun j hj => congrArg (F j) (Function.update_of_ne (Finset.mem_erase.mp hj).1 u ref))
    rw [others,Function.update_self]
    ring
  refine ⟨g,h,?_,?_,?_⟩
  · intro x
    simp only [g,h,Place.unitLift_apply,ratio]
    rw [Finset.prod_div_distrib]
    have ne : (∏ i,F i (ref i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => live i _
    rw [eq ref,eq x]
    field_simp
  · intro i u
    exact ratio i u
  · intro i he u
    apply Units.ext
    apply ν.A.subtype_injective
    rw [show ν.A.subtype (h i u).val = z (Function.update ref i u) * (z ref)⁻¹ from rfl,
      he, mul_inv_cancel₀ (unit ref).ne]
    exact (map_one ν.A.subtype).symm

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
