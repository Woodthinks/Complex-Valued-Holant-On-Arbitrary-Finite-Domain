import Holant.MachineFibreGaugeReadback
import Holant.MachineFibreGaugeExtract
import Holant.MachineFibreSeedFreeMatch
import Holant.MachineFibreSeedExpandedGauge
import Holant.MachineFibreSeedSourceOutput

/-! The physical Pauli lines are read on the same padded row gauge as the
intrinsic finite-field seed detector. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)


section
variable (x : X) (v : Fin (G x).vertices)
open Oracle.Transfer
local notation "W" => (model x).model.scan.Selection

private abbrev gauge_extract_fun (a : (W).LabelsAt v) (i : (W).Positions v)
    (large : d ^ 2 < p x) (small : d < p x)
    {L₀ : Type} [Fintype L₀] [DecidableEq L₀] {A : L₀ → Type}
    [∀ k,Fintype (A k)] [∀ k,DecidableEq (A k)] [∀ k,Nonempty (A k)]
    (number : (W).Positions v → L₀) (inj : Function.Injective number) (letter : ∀ u,(W).Row v a u ≃ A (number u))
    (word : Pauli.Change.Config ((W).Row v a) ≃ (∀ k,A k)) (output : (∀ k,A k) → Ω x)
    (phys : (W).Positions v → Prop) (valid : L₀ → Prop)
    (coords : ∀ z u,word z (number u) = letter u (z u))
    (padding : ∀ k,(∀ u,number u ≠ k) → Subsingleton (A k))
    (matchFree : ∀ u,valid (number u) ↔ phys u)
    (expand : heads.PortExpansion joint x v a large ⟨number,inj⟩ letter word output)
    (C : Type) [Fintype C]
    (e' : A (number i) ≃ C)
    (side : Bool) (same : side = (Many.ends (G x) ⟨v,i.1⟩).2)
    (u : Matrix (Fin (Fintype.card (D × D))) (C × C) (Ω x))
    (r : Matrix (C × C) (Fin (Fintype.card (D × D))) (Ω x))
    (read :
      let searched := heads.physicalPortSearchedRouteSlot joint x v a i.1 i.2 large
      let e₀ := (letter i).trans e'
      let f₀ := e₀.prodCongr e₀
      let idx := Pauli.Sites.Selection.matrixAlphabet D
      u = (if side then searched.Vᵀ else searched.U).submatrix idx f₀.symm ∧
      r = (if side then searched.Uᵀ else searched.V).submatrix f₀.symm idx) :=
  heads.gauge_extract joint x v a i large small (A := A) ⟨number,inj⟩ letter word output
    phys valid coords padding (fun u => (matchFree u).symm) expand
    (Oracle.Transfer.SlotLift.padded_source_family
      (heads.physicalPortMaskRouteSlot x v a i.1 i.2 small)
      (heads.physicalPortSearchedRouteSlot joint x v a i.1 i.2 large)
      (Many.ends (G x) ⟨v,i.1⟩).2 side same (letter i)
      (Pauli.Sites.Selection.matrixAlphabet D) e' u r read (θ x).toRingHom
      (fun (M₀ : Relay.Label D (J x)) b => lineSide b M₀))
end

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape ports portCollect portCollect_read flattenDigits)
open Oracle.Transfer UniformNormalMenus Pauli.Sites.Selection.Plan.Viewed

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
attribute [local instance] VisitBranch.letterNonempty
variable (book : ∀ x,NormalBook (model x).model)
  (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (live : heads.visitCompressedLive joint (q.val.val.val))

local notation "n₀" => (model root).model
local notation "bookinput" => ((n₀).scan.r.updated (n₀).scan.adjusted (book root).original)

private abbrev gauge_with_axes (i : (W).Positions v)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) :=
  heads.gauge_extract_fun joint root v a i (large root) (small root)
    (A := Letter (D := D) t) (fun r => physicalAxis heads joint t q r.1 r.2)
    (physicalAxis_injective heads joint t q)
    (physicalAxisLetter heads joint t q a labels (large root))
    (physicalRowEquiv heads joint t q a labels (large root))
    (fun y => θ root (nativeKet heads joint t q y)) R₀.ready.Free (free heads joint t q)

private abbrev gauge_with_coordinates (i : (W).Positions v)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) :=
  gauge_with_axes heads joint t q book a labels large small i R₀
    (physicalRowEquiv_axis heads joint t q a labels (large root))
    (physicalAxis_absent_subsingleton heads joint t q a labels (large root))

private abbrev gauge_with_free (i : (W).Positions v)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) :=
  gauge_with_coordinates heads joint t q book a labels large small i R₀
    (free_iff heads joint t q book a labels (large root) live R₀)

private abbrev gauge_with_expansion (i : (W).Positions v)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) :=
  gauge_with_free heads joint t q book a labels large small live i R₀
    (nativeKet_expanded_product_gauge_with_slots heads joint t q a labels (large root))


local notation "axis" => (sourceAxis heads joint t first)


private abbrev slotRead
    (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩) :=
  heads.selectedRouteEnd_point_read joint
      (fun y : Input heads joint t => y.val.val.val.origin)
      (fun y => y.val.val.val.start) (fun y => visitSource y.val.val.val)
      (source_sector_live heads joint t first) (slotShape (D := D) t (axis).1)
      (source_shape_fixed heads joint t first) (axis).2
      (source_slot_fixed heads joint t first) (source_slot_positive heads joint t first)
      (fun y => shape_unit (J y.val.val.val.origin) (small y.val.val.val.origin)
        (slotShape (D := D) t (axis).1) (axis).2) q
      (sourceSlot_local_matrices heads joint t first q a labels large i.1 i.2 start)

private abbrev physicalSlotRead
    (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩) :=
  heads.retypedPortRead joint root v a i.1 i.2 (large root)
    (slotShape (D := D) t (axis).1) (axis).2 (slotShape (D := D) t (portIndex heads joint t q i.1))
    (physical_shape_at_port heads joint t q a labels (large root) i.1)
    (congrArg (Letter (D := D) t)
      ((physicalAxis_eq_source heads joint t q i.1 i.2 start).trans (sourceAxis_constant heads joint t q first)))
    (request).start.2 (slotRead heads joint t first q a labels large small i start)

private abbrev gauge_with_output (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) :=
  gauge_with_expansion heads joint t q book a labels large small live i R₀
    (Letter (D := D) t axis)
    (Equiv.cast (congrArg (Letter (D := D) t)
      ((physicalAxis_eq_source heads joint t q i.1 i.2 start).trans (sourceAxis_constant heads joint t q first))))
    (request).start.2 (congrArg Prod.snd start)

abbrev nativeKet_padded_pair (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) :=
  gauge_with_output heads joint t first q book a labels large small live i start R₀ _ _
    (physicalSlotRead heads joint t first q a labels large small i start)

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
