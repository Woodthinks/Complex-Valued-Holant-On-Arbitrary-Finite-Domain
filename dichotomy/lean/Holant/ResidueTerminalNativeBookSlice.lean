import Holant.ResidueTerminalUnitProduct
import Holant.ResidueTerminalNativeIntegralFactors
import Holant.MachineRouteWeightedSlice
import Holant.ResidueNativeBookFactors
import Holant.ResidueTerminalBookBondInvertible
import Holant.MachineRouteWeightedPair

/-! The actual native bond slice is obtained from the book slice by
invertible weights on each end and one invertible spectator scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

private theorem pair_weighted_mapped {I A L : Type} [Fintype I] [DecidableEq I] [CommRing A] [Field L]
    {Y : I → Type} [∀ r, Nonempty (Y r)] (φ : A →+* L)
    (i j : I) (diff : i ≠ j) (u v : Config Y → A) (c : Aˣ) (h : ∀ r,Y r → Aˣ)
    (factor : ∀ q,u q = (c.val * ∏ r,(h r (q r)).val) * v q) (z : PairRest (D := Y) i j) :
    readPairColumn i j diff (fun q => φ (u q)) z =
      slotWeightedPair (readPairColumn i j diff (fun q => φ (v q)) z)
        (fun q => Units.map φ.toMonoidHom (h i q)) (fun q => Units.map φ.toMonoidHom (h j q))
        (Units.map φ.toMonoidHom (c * ∏ r : ({i,j}ᶜ : Finset I), h r.val (z r))) := by
  rw [map_mul,map_prod]
  refine readPairColumn_weighted (D := Y) i j diff _ _ (Units.map φ.toMonoidHom c)
    (fun r q => Units.map φ.toMonoidHom (h r q)) ?_ z
  intro q
  simp only [factor, map_mul, map_prod, Units.val_mul, Oracle.Modular.unit_prod_val, Units.coe_map]
  rfl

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
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

set_option maxHeartbeats 1800000 in
/-- The exact physical native slice and the corresponding book slice
use the same integral endpoint units in the complex and residue fields. -/
theorem native_book_slice_weighted :
    ∃ (c : n.place.Aˣ) (h : ∀ k,(W).Row v a.val k → n.place.Aˣ)
      (ref : Config ((W).Row v a.val)),
      (∀ k ∈ (W).retainedAt f v a.val,∀ u,h k u = 1) ∧
      (∀ k u,n.place.A.subtype (h k u).val =
        book.nativeSlotPart v a k u / book.nativeSlotPart v a k (ref k)) ∧
      ∀ z : PairRest (D := (W).Row v a.val) i j,
        let scalar := c * ∏ p : ({i,j}ᶜ : Finset ((W).Positions v)),h p.val (z p)
        readPairColumn i j different (fun q =>
          complexify n.place n.actualPrimal v ((B).word v a.val q)) z =
          slotWeightedPair (readPairColumn i j different
            (fun q => n.place.A.subtype (book.bookLift v a q)) z)
              (fun q => Units.map n.place.A.subtype (h i q))
              (fun q => Units.map n.place.A.subtype (h j q)) (Units.map n.place.A.subtype scalar) ∧
        readPairColumn i j different (fun q =>
          Descent.reduce n.place n.actualPrimal v ((B).word v a.val q)) z =
          slotWeightedPair (readPairColumn i j different
            (fun q => n.place.reduce (book.bookLift v a q)) z)
              (fun q => Units.map n.place.reduce (h i q))
              (fun q => Units.map n.place.reduce (h j q)) (Units.map n.place.reduce scalar) := by
  obtain ⟨c,h,ref,factor,retained,ratio⟩ := book.native_slot_factors_integral v a
  refine ⟨c,h,ref,retained,ratio,?_⟩
  intro z
  let u := fun q => n.actualPrimal v ((B).word v a.val q)
  exact ⟨pair_weighted_mapped (Y := (W).Row v a.val) n.place.A.subtype i j different u
    (book.bookLift v a) c h factor z,
    pair_weighted_mapped (Y := (W).Row v a.val) n.place.reduce i j different u
    (book.bookLift v a) c h factor z⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
