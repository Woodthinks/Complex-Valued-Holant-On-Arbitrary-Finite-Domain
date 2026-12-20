import Holant.ScalarCoverVertexDelivered
import Holant.ScalarCoverVertexAssembly
import Holant.ScalarCoverBookedSupport

/-! A common family of normalized wire letters for every vertex of a
measured fibre.  Products cancel the reciprocal port scalings. -/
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

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "ν₀" => (model x).model.place

local instance bookedDeliveryAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
local notation "fibre₀" => ((filled) x)
variable (reads : heads.bookedPointReads joint book choice live x large occupied packets)
  (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
local notation "tiles₀" => (fun w =>
  heads.bookedTile joint book choice live x large occupied s w square packets reads)
local notation "P₀" => heads.registerLetter joint book choice live x large occupied pop u

open Quadratic
attribute [local instance] Quadratic.Mixed.portGroup
variable {w₁ : ℕ} (bound : Fintype.card D ≤ w₁) (q : heads.PointBlocks x)
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "live₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)
local notation "gauge₀" => (incidenceGauge (G x) (heads.lineScale x pop bound q u (large x)))
local notation "want₀" => (heads.pointExpectation x pop ((input) x) q u)
local notation "pass₀" => (heads.pointSiteTest x pop bound ((input) x) q u)

variable {L : Type} [Field L] [Algebra (J x) L] [CharP L (p x)]
  {m : ℕ}

include s square reads in
theorem bookedVertex_lifts :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
    ∀ {valid : (fibre₀).Valid w m (Ω x)}
    {ψ : L →ₐ[J x] Ω x} {hp : w < p x}
    (F₀ : Fibre.Placed valid ψ hp) (index : ∀ i,F₀.A.I i)
    (_row : ∀ a,(s.occupation () a).val = heads.choiceLocalRow x (pick₀) (live₀) a)
    (_aligned : ∀ a,heads.siteAligned x bound q u a)
    (_names : F₀.PacketNames)
    (_measured : ∀ i,heads.MeasuredAt joint x pop u (choice x) (live x)
      ((lo).registeredPlace i) ((F₀.A.Q i (index i)).map ψ.toRingHom)),
    F₀.ScaledVertexLifts ψ.toRingHom (ν₀) index
      (fun v => (want₀) ((S x).nodes.order.symm v))
      (fun v => (pass₀) ((S x).nodes.order.symm v)) := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  refine fun {_valid} {_ψ} {_hp} F₀ index row aligned names measured => ?_
  refine F₀.vertex_assembly (ν₀) index _ _ names (tiles₀)
    (heads.booked_global_action joint book choice live x large occupied s square packets reads)
    ((P₀) false) ((P₀) true)
    (heads.bookedPair_at joint book choice live x large occupied s square pop u)
    ?_ (fun v => (gauge₀) ((S x).nodes.order.symm v))
    (incidenceGauge_product (G x) _ (S x).nodes.order.symm) ?_
  · intro a i forward
    exact heads.bookedPacket_fixed joint book choice live x large occupied s a square packets
      reads pop u i forward _ (measured _)
  · intro a N₀
    exact heads.bookedVertex_value joint book choice live x large occupied s a square packets
      reads pop u bound q (row _) (aligned _) (N₀:=N₀)

end Holant.Oracle.Modular.TerminalProjectors
