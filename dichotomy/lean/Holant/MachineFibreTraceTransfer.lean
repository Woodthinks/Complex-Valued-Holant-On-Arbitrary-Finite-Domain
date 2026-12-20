import Holant.MachineFibrePullbackTransfer
import Holant.ResidueTerminalTracePairAlong

/-! After the two local gauge changes the key acts by the selected physical pair and its inverse. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Transfer ClassicalSum.Cycle.Transition
open scoped Classical

variable {X A K L : Type} [Field K] [Field L] [Fintype X] [Fintype A] [DecidableEq A]

theorem pullback_transfer_key (φ : K →+* L) {P Q : Matrix X X K}
    (s : SlotLift P A) (t : SlotLift Q A)
    (F Fback G Gback : Matrix A A L)
    (Fpair : F * Fback = 1 ∧ Fback * F = 1)
    (M N : Matrix A A L) (R Rback : Matrix A A K)
    (key : Matrix (X × X) (X × X) K)
    (keyEq : key = C (s.bridge t R Rback) (t.bridge s Rback R))
    (base : M * N = 1 ∧ N * M = 1)
    (pair : Gback * G = 1 ∧ G * Gback = 1 ∧
      R.map φ * Rback.map φ = 1 ∧ Rback.map φ * R.map φ = 1 ∧
      ∃ c : L,c ≠ 0 ∧ R.map φ = c • (F * M * Gback)) :
    let a := (s.mapField φ).pullBy F Fback Fpair.1 Fpair.2
    let b := (t.mapField φ).pullBy G Gback pair.2.1 pair.1
    key.map φ = C (a.bridge b M N) (b.bridge a N M) := by
  subst key
  obtain ⟨gl,gr,inv,_,c,hc,eq⟩ := pair
  have sf := (s.mapField φ).pullBy_slot F Fback Fpair.1 Fpair.2
  have tf := (t.mapField φ).pullBy_slot G Gback gr gl
  exact pullback_transfer φ s t
    ((s.mapField φ).pullBy F Fback Fpair.1 Fpair.2)
    ((t.mapField φ).pullBy G Gback gr gl)
    F Fback G Gback Fpair.2 Fpair.1 gl gr ⟨sf.1,sf.2,tf.1,tf.2⟩
    M N R Rback c hc base.2 eq inv

end Holant.Oracle.Transfer.SlotLift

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
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

local notation "Z" => (PureInput heads joint t)
local notation "q" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (q z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (q z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)
local notation "i" => (sourceAxis heads joint t first)
local notation "j" => (targetAxis heads joint t first)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))



open ClassicalSum.Cycle.Transition

attribute [local instance] letterNonempty
variable {heads joint large small t first different align}

set_option maxHeartbeats 80000 in
abbrev PureKeyTrace.pullback_key
    (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
    (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  SlotLift.pullback_transfer_key (θ (root z)).toRingHom
    (sourceSlot heads joint t first small z.val)
    ((targetSlot heads joint t first small z.val).retype align)
    (trace.U i) (trace.Uinv i) (trace.targetForward z key) (trace.targetBackward z key)
    (trace.gaugeInverse i) (trace.stamp.pair.submatrix id align) trace.stamp.pairBack
    ((readPairColumn (D := Letter (D := D) t) i j different
      (nativeKet heads joint t z.val) trace.column).submatrix id align)
    trace.back key.2.2 (congrArg (fun a => a.2.2) trace.keyFormula)
    trace.stamp.pairInverse (trace.square_column_projective agree z key)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
