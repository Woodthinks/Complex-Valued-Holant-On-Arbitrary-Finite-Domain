import Holant.ScalarCoverIntegralPointFactor
import Holant.ScalarCoverNativeUnits
import Holant.ScalarCoverIntegralNormalize

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}

private theorem reduce_recorded_product {Y P : Type} [Fintype P] (ν : Place k)
    {whole r : Y → ν.A} {g : Y → ℂ} {m : Y → P → ν.A}
    (source : ∀ y,ν.A.subtype (whole y) = g y)
    (recorded : ∀ y,g y = ν.A.subtype (r y) * ∏ p,ν.A.subtype (m y p)) :
    ∀ y,ν.reduce (whole y) = ν.reduce (r y) * ∏ p,ν.reduce (m y p) := by
  intro y
  have lift : whole y = r y * ∏ p,m y p := by
    apply ν.A.subtype_injective
    rw [source,recorded,map_mul,map_prod]
  rw [lift,map_mul,map_prod]

variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)

variable (edge : Fin G.edges → Equiv.Perm Unit)
  (x : Unit → ∀ v, Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (h : ∀ q e, ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e true
    (x (edge e q) (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e true)) =
      ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e false (x q (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e false)))
  (T : ∀ u, CoverBlock (A:=n.scan.diagonal) (F:=n.placement.slots) x u)
  (rows : IntegralRows n.place book.table x T)

set_option maxHeartbeats 650000 in
/-- The integral book factorization read in the common residue field. -/
abbrev native_reduced_factor (u : Unit × Fin G.vertices) :=
  reduce_recorded_product n.place (book.bookLift_complex u.2 (x u.1 u.2)) (rows.point_factor u)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
