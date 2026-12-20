import Holant.ResidueTerminalPairStamp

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

attribute [local instance] VisitBranch.letterNonempty
set_option genSizeOf false in
set_option genInjectivity false in
structure KeyCoordinates
    (P1 : Type)
    (P2 : Type)
    (P3 : Type)
    (P4 : Type)
    (P5 : ∀ (_ : P2), Prop)
    (P6 : ∀ (_ : P3) (_ : P4), Prop)
    (P7 : ∀ (_ : P1) (_ : P2) (_ : P3), Prop)
    (P8 : ∀ (_ : P1) (_ : P3) (_ : P4), Prop)
    (P9 : Type)
    (P10 : Type)
    (P11 : ∀ (_ : P9) (_ : P10), Prop)
    (P12 : ∀ (_ : P1) (_ : P3) (_ : P9), Prop)
    (P13 : ∀ (_ : P9) (_ : P10), Prop) where
  stamp : P1
  scalar : P2
  U : P3
  Uinv : P4
  scalarLive : P5 scalar
  gaugeInverse : P6 U Uinv
  gaugeTable : P7 stamp scalar U
  localGauge : P8 stamp U Uinv
  column : P9
  back : P10
  columnInverse : P11 column back
  columnProjective : P12 stamp U column
  keyFormula : P13 column back

/-- The same row, gauge, numerical column, and key, including all equalities used for transport. -/
abbrev PureKeyTrace (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z))) :=
  KeyCoordinates
    (PhysicalPairStamp heads joint large t first align z)
    (Ω (root z))
    (∀ k : Axis (D := D) t,Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω (root z)))
    (∀ k : Axis (D := D) t,Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω (root z)))
    (fun scalar => scalar ≠ 0)
    (fun U Uinv => ∀ k,U k * Uinv k = 1 ∧ Uinv k * U k = 1)
    (fun stamp scalar U => (fun y => θ (root z) (nativeKet heads joint t z.val y)) =
        scalar • (Weyl.kron U *ᵥ (fun y => Descent.reduce (model (root z)).model.place
          (model (root z)).model.actualPrimal (site z)
          ((model (root z)).model.placement.viewed.word (site z) stamp.row
            ((physicalRowEquiv heads joint t z.val stamp.row stamp.labels (large (root z))).symm y)))))
    (fun stamp U Uinv => PhysicalGaugeSpec heads joint large t z stamp.row stamp.labels U Uinv)
    (PairRest (D := Letter (D := D) t) i j)
    (Matrix (Letter (D := D) t i) (Letter (D := D) t i) (J (root z)))
    (fun column back => let A := (readPairColumn i j different (nativeKet heads joint t z.val) column).submatrix id align
        A * back = 1 ∧ back * A = 1)
    (fun stamp U column => ∃ c : Ω (root z),c ≠ 0 ∧
        (readPairColumn i j different (nativeKet heads joint t z.val) column).map
          (algebraMap (J (root z)) (Ω (root z))) = c • (U i * stamp.pair * (U j)ᵀ))
    (fun column back => let A := (readPairColumn i j different (nativeKet heads joint t z.val) column).submatrix id align
        let s := sourceSlot heads joint t first small z.val
        let u := (targetSlot heads joint t first small z.val).retype align
        key = (visitSource (q z),visitTarget (q z),ClassicalSum.Cycle.Transition.C
          (s.bridge u A back) (u.bridge s back A)))

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
