import Holant.ScalarCoverBookedGeometry
import Holant.ScalarCoverFilledFibre

/-! Reading the coefficient tape and evaluating its filled fibre in the selected frame. -/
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
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout
local notation "num" => (terminalAxisNumber (model:=model) x)

local notation "layouts" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied)
local instance bookedCoefficientAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

omit [∀ x,Fintype (J x)] in
theorem booked_layout_positive (i : Fin ((S x).formalSize d)) (pure : ((layouts) x).IsPure i) :
    0 < ((layouts) x).degree i :=
  ((heads.choiceJointLayout_pure joint choice live x large (input) (flat) occupied i).mp pure).1

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "positive" => (fun u =>
  heads.booked_layout_positive joint book choice live u large occupied)

abbrev bookedCoefficients : packets.Coefficients :=
  packets.jointCoefficients joint choice live (layouts) (fun _ _ => rfl) (positive)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)

theorem booked_coefficients_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (reads : Data.BondLayout.Reads enc (layouts))
    (selected : Oracle.Book.Read enc (fun u => Oracle.Book.functions (S u).wires (fun _ => Oracle.Book.fixed (Fin d))) choice)
    (ops : l.RingOps false (fun _ => True) enc) :
    packets.ReadCoefficients (coeff) :=
  packets.joint_coefficients_read joint choice live (layouts) (fun _ _ => rfl) (positive)
    data extension reads selected ops

theorem booked_filled_value :
    (packets.filled (coeff) x).value =
      (S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun c => joint.sectors.U ⟨x,c⟩) (fun c => joint.sectors.V ⟨x,c⟩) (choice x) :=
  packets.joint_filled_value joint choice live (layouts) (fun _ _ => rfl) (positive) x


end Holant.Oracle.Modular.TerminalProjectors
