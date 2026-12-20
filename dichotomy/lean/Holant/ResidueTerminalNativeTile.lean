import Holant.ResidueNativeBookFactors
import Holant.MachineTerminalTileCoordinates
import Holant.ScalarCoverFibreData

/-! The normalized native ket keeps the book's registered factor and
incorporates its per-slot valuation units into the pure pair matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option quotPrecheck false
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Bundle
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)

include r in
theorem product_left_out (H : ∀ i,D i → Kˣ) (x : Config D)
    (unit : ∀ i ∈ s,∀ y,H i y = 1) :
    (∏ i,(H i (x i) : K)) =
      ∏ p : h.LeftOut s,
        (H p.val.val.1 (x p.val.val.1) : K) * (H p.val.val.2 (x p.val.val.2) : K) := by
  let t (i : I) := (H i (x i) : K)
  have keep : (∏ i ∈ s,t i) = 1 := Finset.prod_eq_one fun i hi => by
    simp only [t,unit _ hi,Units.val_one]
  calc
    _ = (∏ i ∈ s,t i) * ∏ i ∈ sᶜ,t i := (Finset.prod_mul_prod_compl s t).symm
    _ = ∏ i : ↥(sᶜ),t i.val := by rw [keep,one_mul,Finset.prod_coe_sort]
    _ = _ := by
      rw [← r.outside.prod_comp (fun i : ↥(sᶜ) => t i.val),Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun p _ => ?_
      have first : (r.outside (p,false)).val = p.val.val.1 := h.tip_false_eq p.val
      have last : (r.outside (p,true)).val = p.val.val.2 := h.tip_true_eq p.val
      rw [Fintype.prod_bool,first,last,mul_comm]

end Holant.Pauli.Change.Ready.Retained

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

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  {g : Config ((n.scan.Selection).Row v a.val) → ℂ} {h : Change.Ready g}
  (retained : h.Retained ((n.scan.Selection).retainedAt (n.scan.r.updated n.scan.adjusted book.original) v a.val))

local notation "s" => (W).retainedAt f v a.val
local notation "Pair" => h.LeftOut s

set_option maxHeartbeats 1800000 in
/-- Reduce an exact factorization of the book through its actual integral
lift. The registering matrix and every pure matrix use the same place. -/
theorem reduced_book_factors
    (reg : Slice ((W).Row v a.val) s → n.place.A)
    (pair : ∀ p : Pair, Matrix ((W).Row v a.val p.val.val.1) ((W).Row v a.val p.val.val.2) n.place.A)
    (factor : ∀ x, (book.table v).g a x =
      n.place.A.subtype (reg (fun i => x i.val)) *
        ∏ p : Pair,n.place.A.subtype (pair p (x p.val.val.1) (x p.val.val.2))) :
    ∀ x,n.place.reduce (book.bookLift v a x) = n.place.reduce (reg (fun i => x i.val)) *
      ∏ p : Pair,n.place.reduce (pair p (x p.val.val.1) (x p.val.val.2)) := by
  intro x
  have lift : book.bookLift v a x = reg (fun i => x i.val) *
      ∏ p : Pair,pair p (x p.val.val.1) (x p.val.val.2) := by
    apply n.place.A.subtype_injective
    simpa only [book.bookLift_complex,map_mul,map_prod] using factor x
  rw [lift,map_mul,map_prod]

include retained in
set_option maxHeartbeats 1800000 in
/-- The source for the joint-frame coefficient comparison. The scalar and
pure factors change, while the retained source remains the original book
factor in the same residue field. -/
theorem native_pair_factors
    (reg : Slice ((W).Row v a.val) s → k)
    (pair : ∀ p : Pair, Matrix ((W).Row v a.val p.val.val.1) ((W).Row v a.val p.val.val.2) k)
    (factor : ∀ x,n.place.reduce (book.bookLift v a x) = reg (fun i => x i.val) *
      ∏ p : Pair,pair p (x p.val.val.1) (x p.val.val.2)) :
    ∃ (c : kˣ) (first : ∀ p : Pair,(W).Row v a.val p.val.val.1 → kˣ)
      (last : ∀ p : Pair,(W).Row v a.val p.val.val.2 → kˣ),
      ∀ x : Config ((W).Row v a.val),
        Descent.reduce n.place n.actualPrimal v ((B).word v a.val x) = (c : k) *
          (reg (fun i => x i.val) *
            ∏ p : Pair,(last p (x p.val.val.2) : k) * pair p (x p.val.val.1) (x p.val.val.2) *
              (first p (x p.val.val.1) : k)) := by
  obtain ⟨c,H,native,one⟩ := book.native_slot_factors_reduce v a
  refine ⟨c,fun p => H p.val.val.1,fun p => H p.val.val.2,?_⟩
  intro x
  rw [native,factor,retained.product_left_out H x one]
  simp only [Finset.prod_mul_distrib]
  ring

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
