import Holant.ExplicitApplication
import Holant.KernelExact
import Holant.ScalarCoverOrientedSpin
import Holant.ScalarCoverNativeDetNonzero
import Holant.ScalarCoverNativeProjection
import Holant.ScalarCoverNativeMask
import Holant.ScalarCoverBookedSpins
import Holant.ScalarCoverTileOrder

/-! At every vertex of the occupied physical layout the local letters
read the actual registered wire values and the two ends of every pure
matrix in the orientation used by the solver. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {f : Input ℂ D I}
  (occupation : Unit → ∀ v,Occupied W f v)
  (blocks : ∀ u,CoverBlock (A:=A) (F:=F) occupation u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (table : ∀ v, Book F f L v)
  (entries : IntegralRows ν table occupation blocks)
  (matrices : ∀ p : CoverPair occupation blocks, ResiduePair (K:=k) occupation blocks p)

section Family
variable {J : Type} (site : J → V)
  (occ : ∀ j, Occupied W f (site j))
  (block : ∀ j, Block (A:=A) (F:=F) (f:=f) (site j) (occ j).val)
  (pos : ∀ j, (block j).ready.LeftOut (W.retainedAt f (site j) (occ j).val))
  (pair : ∀ j, Matrix (Book.PairLeft (occ j) (block j) (pos j))
    (Book.PairRight (occ j) (block j) (pos j)) ν.A)

private abbrev indexedMatricesLive
    (M : ∀ j, Matrix (Book.PairLeft (occ j) (block j) (pos j))
      (Book.PairRight (occ j) (block j) (pos j)) k)
    (diag : ∀ j,sectorDiagonalAt ν (M j) (pair j))
    (det : IndexedPairDet ν site occ block pos pair) (j : J) :=
  sectorDiagonalAt.det_nonzero (ν:=ν)
    (d:=Book.pair_card (occ j) (block j) (pos j)) (diag j) (det j)

end Family

/-- Every pure matrix stays live after diagonal scaling. -/
private abbrev sectorMatricesLive
    (diag : sectorDiagonal ν table entries matrices)
    (det : ReducedRows occupation blocks ν table entries) :=
  apply_raw% (indexedMatricesLive (f:=f) (A:=A) (F:=F) (J:=CoverPair occupation blocks) ν)
    (fun p : CoverPair occupation blocks => p.1.2)
    (fun p : CoverPair occupation blocks => occupation p.1.1 p.1.2)
    (fun p : CoverPair occupation blocks => blocks p.1)
    (fun p : CoverPair occupation blocks => p.2)
    entries.val.pure matrices diag det

end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private def matrixAtSite {U : Type} {I : U → Type} {A : (Σ u,I u) → Type}
    (m : ∀ p,A p) (u : U) (i : I u) : A ⟨u,i⟩ := m ⟨u,i⟩

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout
local notation "num" => (terminalAxisNumber (model:=model) x)

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)
local notation "block₀" => (s.blocks (u₀))
local notation "keep₀" => (retained s.occupation (u₀))

local notation "support" => (heads.booked_register_range joint book choice live x large occupied s)
local notation "idx" => (s.registerIndex (lo) (num) (support))
local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "pp" => (heads.bookedPurePortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)
local notation "ar" => ((model x).model.restart.aligned)
local notation "numbered" => ((B).numberedRetainedEnds (sheet) s.occupation s.compatible (ar) (idx))

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))
local notation "pSpin" => (fun b j => Fin ((lo).pureDegree ((lo).pureAddress v j b).1))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)
local notation "degree₀" => (heads.booked_register_degree joint book choice live x large occupied s square)
local notation "spins" => (s.registerSpin (lo) (num) (support) (degree₀))

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)
local notation "twoway" => (heads.bookedPureSpin joint book choice live x large occupied s v square)
private abbrev bookedFirstSpin :=
  apply_raw% (Ready.Retained.firstSpin (D:=(row₀)) (h:=(block₀).ready) (s:=(keep₀))
    (Z:=Fin ((lo).pureArity v))) (pp).index (pp).first (pSpin) (twoway)

private abbrev bookedLastSpin :=
  apply_raw% (Ready.Retained.lastSpin (D:=(row₀)) (h:=(block₀).ready) (s:=(keep₀))
    (Z:=Fin ((lo).pureArity v))) (pp).index (pp).first (pSpin) (twoway)

private abbrev bookedPairEntry := matrixAtSite s.matrices (u₀)

local notation "fs" => (heads.bookedFirstSpin joint book choice live x large occupied s v square)
local notation "ls" => (heads.bookedLastSpin joint book choice live x large occupied s v square)
local notation "M₀" => (heads.bookedPairEntry book choice live x s v)
local notation "outside₀" => ((W).compatibleSet ((input) x) (site₀) (s.occupation () (site₀)).val (block₀).ready)
local notation "ν₀" => (model x).model.place

def bookedRegisterRow (a : ∀ j,(rSpin) j) : Ω x :=
  (ν₀).reduce (s.entries.reg (u₀) (Ready.Retained.registerSource (rr).index (rs) a))

def bookedPureMatrix (j : Fin ((lo).pureArity v)) : Matrix ((pSpin) true j) ((pSpin) false j) (Ω x) :=
  apply_raw% (Ready.Retained.tilePair (D:=(row₀)) (h:=(block₀).ready) (s:=(keep₀))
    (Z:=Fin ((lo).pureArity v))) (pp).index (pp).first
    ((pSpin) false) ((pSpin) true) (fs) (ls) (Ω x) (M₀) j

def bookedTileSource (a : ∀ j,(rSpin) j) (u : ∀ j,(pSpin) false j) (w : ∀ j,(pSpin) true j) :
    Config (row₀) :=
  apply_raw% ((outside₀).tileSource (Y:=Fin ((lo).regArity v)) (Z:=Fin ((lo).pureArity v)))
    (rr).index (pp).index (pp).first (rSpin) ((pSpin) false) ((pSpin) true) (rs) (fs) (ls) a u w

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)
local notation "pairValue" => (heads.bookedPureMatrix joint book choice live x large occupied s v square)
local notation "source₀" => (heads.bookedTileSource joint book choice live x large occupied s v square)

private abbrev bookedPairNonzero :=
  apply_raw% (sectorMatricesLive s.occupation s.blocks (ν₀) (book x).table)
    s.entries s.matrices s.diagonal s.determinant

theorem bookedPureMatrix_nonzero (j : Fin ((lo).pureArity v)) : (pairValue) j ≠ 0 := by
  kernel_exact (apply_raw% (Ready.Retained.tilePair_nonzero (D:=(row₀)) (h:=(block₀).ready)
    (s:=(keep₀)) (Z:=Fin ((lo).pureArity v))) (pp).index (pp).first
    ((pSpin) false) ((pSpin) true) (fs) (ls) (Ω x) (M₀) (inferInstance : Zero (Ω x)) j
    (heads.bookedPairNonzero book choice live x s ⟨(u₀),(pp).index j⟩))

theorem booked_native_row (a : ∀ j,(rSpin) j) (u : ∀ j,(pSpin) false j) (w : ∀ j,(pSpin) true j) :
    (model x).output (site₀) ((B).word (site₀) (s.occupation () (site₀)).val ((source₀) a u w)) =
      (s.weight (u₀) : Ω x) * ((rowValue) a * ∏ j,(pairValue) j (w j) (u j)) :=
  apply_raw% ((outside₀).tileSource_factor (Y:=Fin ((lo).regArity v)) (Z:=Fin ((lo).pureArity v)))
    (rr).index (pp).index (pp).first (rSpin) ((pSpin) false) ((pSpin) true)
    (rs) (fs) (ls) (Ω x) (M₀) a u w (inferInstance : Fintype (Fin ((lo).pureArity v)))
    (inferInstance : CommMonoid (Ω x))
    (fun y => (model x).output (site₀) ((B).word (site₀) (s.occupation () (site₀)).val y))
    ((ν₀).reduce ∘ s.entries.reg (u₀)) (s.weight (u₀) : Ω x) (s.localValue (u₀))

open Descent Channel.Filtration.Physical Channel.Filtration.ReplayOp

local notation "mask₀" => (fun c => (model x).model.placement.plan.mask c (heads.choiceTags choice live x c))

theorem booked_mask_row :
    ∃ c : (Ω x)ˣ, ∀ (a : ∀ j,(rSpin) j) (u : ∀ j,(pSpin) false j) (w : ∀ j,(pSpin) true j),
      compressActive (Many.ends (G x))
        (maskInclusion (K:=Ω x) (mask₀)) (maskRestriction (K:=Ω x) (mask₀))
        (Descent.reduce (ν₀) (model x).model.actualPrimal) (site₀) (s.maskDigits (site₀) ((source₀) a u w)) =
          (c : Ω x) * ((rowValue) a * ∏ j,(pairValue) j (w j) (u j)) := by
  refine Exists.elim (s.mask_factorization (site₀)) fun c hc => ?_
  refine ⟨c,fun a u w => ?_⟩
  kernel_exact (apply_raw% ((outside₀).tileSource_factor (Y:=Fin ((lo).regArity v)) (Z:=Fin ((lo).pureArity v)))
    (rr).index (pp).index (pp).first (rSpin) ((pSpin) false) ((pSpin) true)
    (rs) (fs) (ls) (Ω x) (M₀) a u w (inferInstance : Fintype (Fin ((lo).pureArity v)))
    (inferInstance : CommMonoid (Ω x))
    (fun y => compressActive (Many.ends (G x))
      (maskInclusion (K:=Ω x) (mask₀)) (maskRestriction (K:=Ω x) (mask₀))
      (Descent.reduce (ν₀) (model x).model.actualPrimal) (site₀) (s.maskDigits (site₀) y))
    ((ν₀).reduce ∘ s.entries.reg (u₀)) (c : Ω x) hc)

theorem bookedRegisterRow_read (y : ∀ i,Fin ((lo).regDegree i)) :
    (rowValue) (fun j => y ((lo).regAddress v j).1) =
      (B).numberedRetainedRow (sheet) s.occupation s.compatible (ar) (idx) (ν₀) s.entries.reg (u₀)
        (fun i => let k := ((numbered) ⟨(u₀),i⟩).1
                  ((spins) k).symm (y k)) := by
  apply congrArg ((ν₀).reduce ∘ s.entries.reg (u₀))
  funext i
  obtain ⟨j,rfl⟩ := (rr).index.surjective i
  exact (Ready.Retained.registerSource_apply (rr).index (rs) (fun j => y ((lo).regAddress v j).1) j).trans
    (heads.bookedRegSpin_read joint book choice live x large occupied s v square j y)

end Holant.Oracle.Modular.TerminalProjectors
