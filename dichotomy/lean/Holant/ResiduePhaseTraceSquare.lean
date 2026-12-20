import Holant.ResiduePhaseSquareGauge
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

namespace Holant.Oracle.Chart.Transfer
open Matrix
variable {A B J K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Field J] [Field K] (e : A ≃ B)

theorem map_same_square (θ φ : J →+* K) (same : φ = θ)
    (M : Matrix A B J) (back : Matrix A A J) (U : Matrix A A K)
    (V W : Matrix B B K) (pair : Matrix A B K)
    (g : V * W = 1 ∧ W * V = 1)
    (h : M.submatrix id e * back = 1 ∧ back * M.submatrix id e = 1)
    (rel : ∃ c : K,c ≠ 0 ∧ M.map φ = c • (U * pair * Vᵀ)) :
    let R := (M.submatrix id e).map θ
    let Gback := (Vᵀ).submatrix e e
    let G := (Wᵀ).submatrix e e
    Gback * G = 1 ∧ G * Gback = 1 ∧
      R * back.map θ = 1 ∧ back.map θ * R = 1 ∧
      ∃ c : K,c ≠ 0 ∧ R = c • (U * (pair.submatrix id e) * Gback) := by
  subst φ
  exact map_retained_square e θ M back U V W pair g h rel

end Holant.Oracle.Chart.Transfer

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



/-- The selected searched column, after identifying its two letters,
uses the same native pair and the transpose of the target gauge. -/
abbrev PureKeyTrace.square_column_projective
    (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
    (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  Oracle.Chart.Transfer.map_same_square align (θ (root z)).toRingHom
    (algebraMap (J (root z)) (Ω (root z))) (agree (root z))
    (readPairColumn (D := Letter (D := D) t) i j different (nativeKet heads joint t z.val) trace.column)
    trace.back (trace.U i) (trace.U j) (trace.Uinv j) trace.stamp.pair
    (trace.gaugeInverse j) trace.columnInverse trace.columnProjective

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
