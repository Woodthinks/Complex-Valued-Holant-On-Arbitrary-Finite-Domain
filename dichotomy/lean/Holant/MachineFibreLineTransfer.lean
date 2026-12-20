import Holant.MachineFibreLineEntry
import Holant.MachineFibreLineTransport
import Holant.ClassicalRouteBondPoint
import Holant.ClassicalRouteRegisteredPhase

/-! A pure step transports every registered line forward, and every target line has a source. This is a statement about the actual key read by the algorithm. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "visit₀" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "W₀" => (model x).model.scan.Selection
local notation "f₀" => heads.bookInput book x
local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "plain₀" => (fun q : (W₀).Formal => ((model x).playback.frame (model x).gauge q.1).routeSpin)
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint


open Oracle.Transfer Channel.Filtration.Controlled Pauli.Route
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "n₁" => (model x).model
local notation "w₁" => (n₁).scan.Selection
local notation "ν₁" => (n₁).place
local notation "φ₁" => (θ x).toRingHom
local notation "pin₁" => Many.ends (G x)
local notation "phase₁" => (n₁).scan.r.updated (n₁).scan.adjusted (n₁).phase
local notation "grid₁" => (model x).playback
local notation "charts₁" => Pauli.Sites.Selection.packets (n₁).placement.charts
local notation "phys₁" => (PhysicalLines charts₁)
local notation "enc₁" => (heads.encodePoint x)
local notation "frame₁" => ((grid₁).frame (model x).gauge)
local notation "pLine₁" => (fun u : (w₁).Point =>
  LineList (ν₁) (φ₁) ((frame₁) u.1).routeSpin ((enc₁) u).1.2 ((phys₁) u)
    (heads.lineAt x ((enc₁) u)))

local notation "active₁" => (fun u : visit₀ => heads.visitOccupied live₀ u ∧ pure₀ u)
local notation "req₁" => (heads.physicalVisitRequest x)
local notation "hit₁" => ((w₁).hit f₀)
local notation "pair₁" => (fun a b => (w₁).localBond f₀ a b)
local notation "physKey₁" => (fun (v : Fin (G x).vertices) (a : (w₁).LabelsAt v)
    (i j : (w₁).Positions v) => req₁ ((w₁).point v a i) a j)

omit [∀ x,Fintype (J x)] in
theorem lineList_transfer (read : heads.TrialLineRead joint book selected x)
    (v : Fin (G x).vertices) (a : (w₁).LabelsAt v) (i j : (w₁).Positions v)
    (active : hit₁ ((w₁).point v a i)) {c : ℂ}
    (hr : Change.Ready (c • (w₁).ketAt f₀ v a)) (bond : hr.Bond i j)
    (u : active₁ (physKey₁ v a i j)) :
    let q := physKey₁ v a i j
    heads.CoversLines x ((enc₁) ((w₁).point v a i)) ((enc₁) ((w₁).point v a j))
      (lineAction e₀ q.start.2 q.finish.2 (selected ⟨q,u⟩).2.2) := by
  let P := (w₁).point v a i
  let Q := (w₁).point v a j
  let T := (w₁).transition f₀ v i j a
  have branch : (w₁).localBond f₀ P Q := ⟨v,a,c,hr,i,j,bond,rfl,rfl⟩
  have hit := branch.hit.mp active
  have H := (n₁).restart.valid
  have flat := heads.bookInput_flat book x
  have src := heads.lineList_entry book x P active
  have dst := heads.lineList_exit book x Q hit
  have marked := hit_witnessed H flat P active
  obtain ⟨Z,wire⟩ := (w₁).to_peer Q
  have flip := wire.physicalLines_flip (n₁).placement.coherent.packet (fun _ => rfl)
  apply LineList.transport src dst e₀ (selected ⟨physKey₁ v a i j,u⟩).2.2 T
    (read v i j (Ne.symm bond.2.1) a active u)
  · intro X line
    obtain ⟨Y,hy,eq⟩ := physicalLines_step (charts₁) flat v a i j hr bond H flat.available marked X line
    exact eq.symm ▸ (flip Y).mpr hy
  · intro Y line
    have hy := (flip (lineSide true Y)).mp line
    exact (physicalLines_bond (charts₁) flat v a i j hr bond H flat.available marked
      (lineSide true Y)).mp hy

end Holant.Oracle.Modular.TerminalProjectors
