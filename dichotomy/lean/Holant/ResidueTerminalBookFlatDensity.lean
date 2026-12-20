import Holant.ResidueTerminalBookBlock
import Holant.MachineRouteFlatUnitary

/-! Every non-bond pair of an actual occupied book row has scalar
identity Gram density in its physical slot coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl
open Channel.Filtration.ReplayOp
open scoped Classical ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)
  (align : (n.scan.Selection).Row v a.val i ≃ (n.scan.Selection).Row v a.val j)

theorem book_flat_product_density (notBond : ¬T.ready.Bond i j) :
    ∃ c : ℂ,c ≠ 0 ∧
      let A := Matrix.of (flattenPair i j different
        («f» := fun _ : Unit => (book.table v).g a) align ())
      A * Aᴴ = c • (1 : Matrix ((W).Row v a.val i × (W).Row v a.val i)
        ((W).Row v a.val i × (W).Row v a.val i) ℂ) := by
  let t := T.c
  let κ := (book.table v).κ a
  let U (p : (W).Positions v) := (rowFrame n.placement.slots v a.val p).val
  have tLive : t ≠ 0 := fun z => T.nz (by simp [t,z])
  have κLive : κ ≠ 0 := (book.table v).phase_ne_zero a
  have flat : FlatSlots (t • (W).ketAt f v a.val) :=
    ((n.scan.flat book.original).flat v a.val a.property).scaled tLive
  have left (p : (W).Positions v) : (U p)ᴴ * U p = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (rowFrame n.placement.slots v a.val p).property
  have right (p : (W).Positions v) : U p * (U p)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (rowFrame n.placement.slots v a.val p).property
  obtain ⟨c,hc,density⟩ := flattenPair_flat_product_unitary i j different align
    (t • (W).ketAt f v a.val) flat T.ready notBond U left right
  have row : Change.kron U *ᵥ (t • (W).ketAt f v a.val) =
      (t * κ) • (book.table v).g a := by
    rw [Matrix.mulVec_smul]
    funext z
    change t * ket n.placement.slots f v a.val z = (t * κ) * (book.table v).g a z
    rw [(book.table v).form a z]
    ring
  have nonzero : t * κ ≠ 0 := mul_ne_zero tLive κLive
  dsimp only at density
  rw [row,flattenPair_density_smul i j different align (t * κ) ((book.table v).g a)] at density
  let z := (t * κ) * star (t * κ)
  have zLive : z ≠ 0 := mul_ne_zero nonzero (star_ne_zero.mpr nonzero)
  refine ⟨z⁻¹ * c,mul_ne_zero (inv_ne_zero zLive) (ne_of_gt hc),?_⟩
  have cancel {E : Type} [DecidableEq E] (A : Matrix E E ℂ)
      (h : z • A = c • (1 : Matrix E E ℂ)) : A = (z⁻¹*c) • (1 : Matrix E E ℂ) := by
    rw [← smul_smul,← h,inv_smul_smul₀ zLive]
  exact cancel _ density

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
