import Holant.ResiduePhaseSlotEq
import Holant.MachineRouteOrientedSlotGauge
import Holant.MachineRouteBridgeGauge
import Holant.ClassicalRouteGaugeBridge
import Holant.ClassicalRouteIntegralSlice
import Holant.ResidueTerminalPureKeyTrace
import Holant.ResidueTerminalVisitBranchPure
import Holant.ResidueTerminalVisitSourceSlot
import Holant.ResidueTerminalVisitTargetSlot

/-! The data used to construct a pure numerical key, retained together
with the physical row, selected slice and product gauge. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))
variable {heads joint large small t first different align}
local notation "Z" => (PureInput heads joint t)
local notation "q" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (q z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (q z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)
local notation "i" => (sourceAxis heads joint t first)
local notation "j" => (targetAxis heads joint t first)



/-- Pull the searched source slot back to the physical native axis
using the same gauge that appears in this trace's selected column. -/
def PureKeyTrace.sourcePullback (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  (((sourceSlot heads joint t first small z.val).mapField (θ (root z)).toRingHom).pullBy
    (trace.U i) (trace.Uinv i) (trace.gaugeInverse i).1 (trace.gaugeInverse i).2)

def PureKeyTrace.targetForward (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  ((trace.Uinv j)ᵀ).submatrix align align

def PureKeyTrace.targetBackward (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  ((trace.U j)ᵀ).submatrix align align

private theorem transpose_by_equiv {A B k : Type} [Fintype A] [Fintype B] [Field k]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (U V : Matrix B B k)
    (inv : U * V = 1 ∧ V * U = 1) :
    (Vᵀ).submatrix e e * (Uᵀ).submatrix e e = 1 ∧ (Uᵀ).submatrix e e * (Vᵀ).submatrix e e = 1 := by
  constructor
  · rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,inv.1,Matrix.transpose_one,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,inv.2,Matrix.transpose_one,Matrix.submatrix_one_equiv]

abbrev PureKeyTrace.targetInverse (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  transpose_by_equiv align (trace.U j) (trace.Uinv j) (trace.gaugeInverse j)

def PureKeyTrace.targetPullback (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  ((((targetSlot heads joint t first small z.val).retype align).mapField (θ (root z)).toRingHom).pullBy
    (((trace.Uinv j)ᵀ).submatrix align align) (((trace.U j)ᵀ).submatrix align align)
    (trace.targetInverse z key).1 (trace.targetInverse z key).2)


end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
