import Holant.ScalarCoverBookedCoefficients
import Holant.ResidueTerminalActualBond

/-! The numerical bond decision supplies the layout used to read the
booked fibre. Its packet, coefficient and solver queries all refer to
the same physical positions. -/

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

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)

local notation "layouts" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied)
local instance bookedAlphabetAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (extension : Extension.Indexed enc (Data.order (terminalData T G ρ e i₀ z)) l)
  (selected : Oracle.Book.Read enc (fun u => Oracle.Book.functions ((terminalData T G ρ e i₀ z) u).wires (fun _ => Oracle.Book.fixed (Fin (Fintype.card D)))) choice)
  (ops : l.RingOps false (fun _ => True) enc)
  {m : ℕ} (arity : ∀ x v,Fintype.card (((terminalData T G ρ e i₀ z) x).I v) ≤ m)

include square data extension selected ops arity

omit [∀ x,Fintype (J x)] in
theorem booked_layout_reads : Data.BondLayout.Reads enc (layouts) :=
  heads.choiceJointLayout_reads_numerical joint book choice live square occupied
    data ops extension arity selected

theorem booked_coefficients_read_numerical : packets.ReadCoefficients (coeff) :=
  heads.booked_coefficients_read joint book choice live large occupied packets data extension
    (heads.booked_layout_reads joint book choice live large occupied square data extension selected ops arity)
    selected ops

theorem booked_filled_access : Quadratic.Mixed.WeylNetwork.Fibre.Access enc l (filled) :=
  packets.filled_access (coeff)
    (heads.booked_layout_reads joint book choice live large occupied square data extension selected ops arity).physical
    ops (heads.booked_coefficients_read_numerical joint book choice live large occupied packets
      square data extension selected ops arity)

theorem booked_answer_of_valid [∀ u,IsAlgClosed (Ω u)] [∀ u,Fact (p u).Prime] {bound : ℕ}
    (valid : ∀ u,letI : Algebra (J u) (Ω u) := (θ u).toRingHom.toAlgebra; ((filled) u).Valid w bound (Ω u)) (hp : ∀ u,w < p u) :
    l.Item false (fun _ => True) enc (fun u =>
      (S u).terminalSectorValue (algebraMap (K u) (J u))
        (fun c => joint.sectors.U ⟨u,c⟩) (fun c => joint.sectors.V ⟨u,c⟩) (choice u)) := by
  let _ : ∀ u,Algebra (J u) (Ω u) := fun u => (θ u).toRingHom.toAlgebra
  have reads := heads.booked_layout_reads joint book choice live large occupied square data extension selected ops arity
  have read : packets.ReadCoefficients (coeff) :=
    heads.booked_coefficients_read_numerical joint book choice live large occupied packets
      square data extension selected ops arity
  have value := packets.answer (coeff) reads.physical ops read valid hp
  have same : (fun u => ((filled) u).value) =
      (fun u => (S u).terminalSectorValue (algebraMap (K u) (J u))
        (fun c => joint.sectors.U ⟨u,c⟩) (fun c => joint.sectors.V ⟨u,c⟩) (choice u)) :=
    funext fun u => heads.booked_filled_value joint book choice live u large occupied packets
  rw [same] at value
  exact value

end Holant.Oracle.Modular.TerminalProjectors
