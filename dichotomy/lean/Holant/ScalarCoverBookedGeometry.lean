import Holant.ScalarCoverNativeIndex
import Holant.ScalarCoverTerminalLayout
import Holant.ResidueTerminalBookLayout

/-! A physical labelling yields the same retained positions and degrees
as its computed layout. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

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
local notation "d" => Fintype.card D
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

def choiceTags (c : (S x).C) : (W).J (headAt (Many.ends (G x)) c) :=
  heads.tag ⟨x,c⟩ ⟨choice x c,live x c⟩

abbrev BookedSector := (book x).NativeSector (sheet) (heads.choiceTags choice live x)

theorem choiceTags_row (v : Fin (G x).vertices) :
    (B).sectorLabels (heads.choiceTags choice live x) v =
      heads.choiceLocalRow x (choice x) (live x) v :=
  heads.choiceRow_eq_of_labels choice live x v _ ((B).sectorLabels_read (heads.choiceTags choice live x) v)

theorem bookedSector_row (s : heads.BookedSector book choice live x) (v : Fin (G x).vertices) :
    (s.occupation () v).val = heads.choiceLocalRow x (choice x) (live x) v :=
  heads.choiceRow_eq_of_labels choice live x v _ (s.port_label v)

theorem bookedSector_occupied (s : heads.BookedSector book choice live x) (v : Fin (G x).vertices) :
    (W).ketAt (heads.bookInput book x) v (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0 := by
  rw [← heads.bookedSector_row book choice live x s v]
  exact (s.occupation () v).property

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout
local notation "num" => (terminalAxisNumber (model:=model) x)

theorem booked_register_range (i : Fin ((S x).formalSize d)) :
    i ∈ Set.range ((B).formalRetained (sheet) s.occupation (num)) ↔ (lo).retained i :=
  heads.terminalAxis_register_range joint choice live x large (input) (flat) occupied
    (sheet) s.occupation (heads.bookedSector_row book choice live x s) i

theorem booked_pure_range (i : Fin ((S x).formalSize d)) :
    i ∈ Set.range (terminalPureNumber (model:=model) x (input) (sheet) s.occupation) ↔ (lo).pure i :=
  heads.terminalAxis_pure_range joint choice live x large (input) (flat) occupied
    (sheet) s.occupation (heads.bookedSector_row book choice live x s) i

local notation "support" => (heads.booked_register_range joint book choice live x large occupied s)

theorem booked_axis_place (w : (B).KeptWire (sheet) s.occupation) :
    (lo).registeredPlace (s.registerIndex (lo) (num) (support) w) =
      terminalAxisPlace (model:=model) x w.val :=
  (s.registerIndex_place (lo) (num) (support) w).trans
    (terminalAxisNumber_place (model:=model) x w.val)

theorem booked_axis_placeCast (w : (B).KeptWire (sheet) s.occupation) :
    (lo).registeredPlaceCast (s.register_count (lo) (num) (support))
      ((B).orderedRetainedNumber (sheet) s.occupation (num) w) =
      terminalAxisPlace (model:=model) x w.val :=
  heads.booked_axis_place joint book choice live x large occupied s w

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

include square in
theorem booked_axis_degree (w : TerminalAxis (model:=model) x) :
    Fintype.card ((B).axisCarrier s.occupation w) = (lo).degree ((num) w) :=
  heads.terminalAxis_carrier joint choice live x large (input) (flat) occupied
    s.occupation square (fun c => congrFun s.labels c) w

include square in
theorem booked_register_degree (w : (B).KeptWire (sheet) s.occupation) :
    Fintype.card ((B).axisCarrier s.occupation w.val) = (lo).degree ((num) w.val) :=
  heads.booked_axis_degree joint book choice live x large occupied s square w.val


end Holant.Oracle.Modular.TerminalProjectors
