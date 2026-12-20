import Holant.ScalarCoverBookedLayout
import Holant.ScalarCoverBookedSlotAction
import Holant.ScalarCoverSlotLoaded
import Holant.ScalarCoverChosenTile

/-! Anchor support and the native retained contraction agree in
the occupied book. Every local chart is identified by the same
physical wire array and the original retained row. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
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

local notation "support" => (heads.booked_register_range joint book choice live x large occupied s)
local notation "ar" => ((model x).model.restart.aligned)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)
local notation "degree₀" => (heads.booked_register_degree joint book choice live x large occupied s square)

open Pauli.Change Oracle.Chart.Weyl
local notation "ν₀" => (model x).model.place

local instance bookedSupportAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array

open Descent

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

local notation "pointReads" => (heads.bookedPointReads joint book choice live x large occupied packets)

local notation "tiles₀" => (fun (reads : (pointReads)) w =>
  heads.bookedTile joint book choice live x large occupied s w square packets reads)
local notation "fibre₀" => ((filled) x)

omit [∀ x,Fintype (J x)] in
theorem bookedRegisterTrace_formula :
    heads.bookedRegisterTrace joint book choice live x large occupied s square =
      ∑ y : ∀ i,Fin ((lo).regDegree i), ∏ w : Fin (S x).nodes.entries.length,
        heads.bookedRegisterRow joint book choice live x large occupied s w square
          (fun j => y ((lo).regAddress w j).1) := by
  let drop : Unit × Fin (G x).vertices ≃ Fin (G x).vertices :=
    ⟨Prod.snd,fun i => ((),i),fun ⟨(),_⟩ => rfl,fun _ => rfl⟩
  unfold bookedRegisterTrace NormalBook.NativeSector.registerTrace registerContraction
  refine Finset.sum_congr rfl fun y _ => ?_
  symm
  exact Fintype.prod_equiv ((S x).nodes.order.symm.trans drop.symm) _ _
    (fun w => heads.bookedRegisterRow_read joint book choice live x large occupied s w square y)

theorem booked_global_action (reads : (pointReads)) :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
    globalAction (fibre₀).reg.p (D:=(fibre₀).reg.D)
      (fun w => (tiles₀ reads w).slot) (fun w => (tiles₀ reads w).unslot) := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  let Z (i : Fin ((lo).regBook.entries.length)) :=
    heads.registeredArray joint choice live x ((lo).registeredPlace i)
  let entry (i : Fin ((lo).regBook.entries.length)) :=
    Matrix.of (fun a b : Fin ((lo).regDegree i) × Fin ((lo).regDegree i) =>
      Z i (a.1.val,a.2.val) (b.1.val,b.2.val))
  refine ⟨entry,fun w j => ?_⟩
  refine (heads.bookedTile_spec joint book choice live x large occupied s w square packets reads).elim
    fun H slots => ?_
  refine slots.elim fun R₁ props => ?_
  have test := props.2.2.1
  have slot := props.2.2.2.2.1
  have back := props.2.2.2.2.2.1
  unfold slotActionAt
  dsimp only
  rw [slot,back]
  exact heads.bookedSlot_action joint book choice live x large occupied s w square H R₁ test j

theorem booked_loaded_trace (reads : (pointReads)) (hlive : (fibre₀).LoadLive) :
    heads.bookedRegisterTrace joint book choice live x large occupied s square ≠ 0 := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  let tiles := (tiles₀) reads
  have hit := (fibre₀).loaded_native tiles
    (heads.booked_global_action joint book choice live x large occupied s square packets reads) hlive
  have formula : Quadratic.Mixed.eval (fibre₀).reg.p (D:=(fibre₀).reg.D) (fun w => (tiles w).registered) =
      heads.bookedRegisterTrace joint book choice live x large occupied s square := by
    refine Eq.trans ?_ (heads.bookedRegisterTrace_formula joint book choice live x large occupied s square).symm
    refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun w _ => ?_
    refine (heads.bookedTile_spec joint book choice live x large occupied s w square packets reads).elim
      fun _ slots => ?_
    refine slots.elim fun _ props => ?_
    exact congrFun props.2.2.2.1 _
  exact ne_of_eq_of_ne formula.symm hit

include square in
theorem booked_registered_support (reads : (pointReads)) (hlive : (fibre₀).LoadLive) :
    (∑ y : (B).KeptWord (sheet) s.occupation, ∏ u : Unit × Fin (G x).vertices,
      (ν₀).reduce (s.entries.reg u ((B).keptRow (sheet) s.occupation s.compatible (ar) y u))) ≠ 0 := by
  exact ne_of_eq_of_ne (s.registerTrace_eq (lo) (num) (support) (degree₀))
    (heads.booked_loaded_trace joint book choice live x large occupied s square packets reads hlive)

end Holant.Oracle.Modular.TerminalProjectors
