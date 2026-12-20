import Holant.MachineRegisteredBookRotation
import Holant.ScalarCoverProbeBook

/-! Compare the normalized physical row with the coefficients protected
at the chosen place, using exactly the recorded frame on each slot. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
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
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)

local notation "row₀" => ((W).Row v a.val)
local notation "U₀" => (fun i => (rowFrame n.placement.slots v a.val i).val)
local notation "ket₀" => (T.c • (W).ketAt f v a.val)

theorem book_coefficients :
    ∃ C' : ∀ i,Channel.Op (row₀ i),
      (∀ i,U₀ i * C' i = 1 ∧ C' i * U₀ i = 1) ∧
      ∃ Q : Coefficients n.place ket₀ U₀,
        Q.primal = book.bookLift v a ∧ Q.dual = book.starBookLift v a := by
  have left (i) : (U₀ i)ᴴ * U₀ i = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (rowFrame n.placement.slots v a.val i).property
  have rotation : Oracle.Chart.Weyl.kron U₀ *ᵥ (W).ketAt f v a.val =
      (book.table v).κ a • (n.place.A.subtype ∘ book.bookLift v a) := by
    funext z
    change ket n.placement.slots f v a.val z =
      (book.table v).κ a * n.place.A.subtype (book.bookLift v a z)
    rw [book.bookLift_complex]
    exact (book.table v).form a z
  have nonzero : T.c ≠ 0 := by
    intro zero
    exact T.nz (by rw [zero,zero_smul]; rfl)
  have eq : Oracle.Chart.Weyl.kron U₀ *ᵥ ket₀ =
      (T.c * (book.table v).κ a) • (n.place.A.subtype ∘ book.bookLift v a) := by
    rw [Matrix.mulVec_smul,rotation,smul_smul]
  have dual : n.place.A.subtype ∘ book.starBookLift v a =
      star (n.place.A.subtype ∘ book.bookLift v a) := by
    funext z
    change n.place.A.subtype (book.starBookLift v a z) =
      star (n.place.A.subtype (book.bookLift v a z))
    rw [book.starBookLift_complex,book.bookLift_complex]
  exact ⟨fun i => (U₀ i)ᴴ,fun i => ⟨mul_eq_one_comm.mp (left i),left i⟩,
    Coefficients.ofRotation (book.bookLift v a) (book.starBookLift v a) (book.probe_norm v a)
      left dual _ (mul_ne_zero nonzero ((book.table v).phase_ne_zero a)) eq,rfl,rfl⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
