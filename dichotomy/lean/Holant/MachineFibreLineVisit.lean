import Holant.MachineFibreLineTransfer
import Holant.MachineFibreBookedGeometry
import Holant.ResidueTerminalBookPhysicalBlock
import Holant.ResidueTerminalVisitRecover

/-! The local line map depends only on the original visit request. Occupation and reachability identify its physical input in the chosen book. -/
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

local notation "seed₁" => (heads.pointFreeSeed live₀ pure₀)
local notation "step₁" => (heads.pointStep live₀ pure₀)
local notation "reach₁" => (fun x => Oracle.Propagation.closure (seed₁ x) (step₁ x))
local notation "key₁" => (fun (q : visit₀) (h : active₁ q) => selected ⟨q,h⟩)


def ActiveLineMove (q : visit₀) : Prop :=
  let a : Data.TerminalPoint S d d q.origin := (q.start,visitSource q)
  let b : Data.TerminalPoint S d d q.origin := (Data.formalFlip q.finish,visitTarget q)
  reach₁ q.origin a → ∀ h : active₁ q,
    heads.CoversLines q.origin a b
      (lineAction (Pauli.Sites.Selection.matrixAlphabet D) q.start.2 q.finish.2 (key₁ q h).2.2)

omit [∀ x,Fintype (J x)] in
theorem line_reach_hit (agree : heads.BookedBondMatch joint book) (u : (w₁).Point)
    (reach : reach₁ x (enc₁ u)) : hit₁ u := by
  obtain ⟨start,edge⟩ := heads.booked_reach_of_geometry joint book agree
  have compare := heads.point_closure_numbered x (seed₁ x) (step₁ x) ((w₁).starts phase₁)
    ((w₁).link phase₁) (start x) (edge x)
    (fun _ h => heads.point_seed_present live₀ pure₀ h)
    (fun _ _ h => heads.point_step_present_right live₀ pure₀ h) u
  exact (book x).scaled.hit.mp (compare.mp reach)

omit [∀ x,Fintype (J x)] in
theorem line_visit_point (agree : heads.BookedBondMatch joint book)
    (read : heads.TrialLineRead joint book selected x)
    (v : Fin (G x).vertices) (a : (w₁).LabelsAt v) (i j : (w₁).Positions v) :
    heads.ActiveLineMove joint selected (physKey₁ v a i j) := by
  let u := (w₁).point v a i
  let q := req₁ u a j
  let y := (w₁).point v a j
  have start : (q.start,visitSource q) = enc₁ u :=
    Prod.ext (heads.physicalVisitRequest_start x u a j)
      (heads.physicalVisitRequest_source_point x u a j rfl)
  have finish : (Data.formalFlip q.finish,visitTarget q) = enc₁ y :=
    Prod.ext (heads.physicalVisitRequest_exit x u a j)
      (heads.physicalVisitRequest_target_point x u a j)
  intro reach h
  have active := heads.line_reach_hit joint book x agree u (start ▸ reach)
  have occ : (w₁).ketAt f₀ v a ≠ 0 :=
    (heads.physicalVisitRequest_live_iff joint book x u a j).mp h.1.2
  let block := (book x).physicalBlock v ⟨a,occ⟩
  have b := (agree x u a _ block.ready j).mp h.2
  have moves := heads.lineList_transfer joint book selected x read v a i j active block.ready b h
  rw [← start,← finish] at moves
  exact moves

omit [∀ x,Fintype (J x)] in
theorem line_visit_request (agree : heads.BookedBondMatch joint book)
    (read : heads.TrialLineRead joint book selected x)
    (u : (w₁).Point) (a : (w₁).LabelsAt u.1.1)
    (j : (w₁).Positions u.1.1) (source : a u.1.2 = u.2.1) :
    heads.ActiveLineMove joint selected (req₁ u a j) := by
  rcases u with ⟨⟨v,h⟩,r,i⟩
  change a h = r at source
  have eq := congrArg (fun z : ((w₁).item ⟨v,h⟩).J => req₁ ⟨⟨v,h⟩,z,i⟩ a j) source
  exact Eq.mp (congrArg (heads.ActiveLineMove joint selected) eq)
    (heads.line_visit_point joint book selected x agree read v a ⟨h,i⟩ j)

end Holant.Oracle.Modular.TerminalProjectors
