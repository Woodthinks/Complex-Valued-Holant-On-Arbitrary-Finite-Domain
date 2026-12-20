import Holant.ScalarCoverVertexDispatch
import Holant.ScalarCoverVertexOccupied
import Holant.ScalarCoverVertexApply

/-! A single local lift agrees with the measured eigenvalue and
detects the physical support predicate on the same occupied row. -/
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

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "ν₀" => (model x).model.place

local instance bookedDeliveredAlgebra (u : X) : Algebra (S u).K (J u) :=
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
local notation "tile₀" =>
  (heads.bookedTile joint book choice live x large occupied s v square packets reads)
local notation "P₀" => heads.registerLetter joint book choice live x large occupied pop u
local notation "labels₀" => (s.occupation () (site₀)).val
local notation "use₀" => (into (D := (fibre₀).reg.D) (G := (fibre₀).reg.D)
  (fibre₀).reg.p ((P₀) true) ((P₀) false) v)

open Quadratic
attribute [local instance] Quadratic.Mixed.portGroup
variable {w₁ : ℕ} (bound : Fintype.card D ≤ w₁) (q : heads.PointBlocks x)
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "live₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)
local notation "gauge₀" => (incidenceGauge (G x) (heads.lineScale x pop bound q u (large x)))
local notation "want₀" => (heads.pointExpectation x pop ((input) x) q u)
local notation "pass₀" => (heads.pointSiteTest x pop bound ((input) x) q u)

theorem bookedVertex_value
    (row : (labels₀) = heads.choiceLocalRow x (pick₀) (live₀) (site₀))
    (aligned : heads.siteAligned x bound q u (site₀))
    {A₀ : Type} [Fintype A₀] {X₀ Y₀ : A₀ → Ω x} {N₀ : Matrix A₀ A₀ (Ω x)}
    (residue : Follows X₀ Y₀ N₀) (norm : Y₀ ⬝ᵥ X₀ = 1)
    (matchLine : letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
      ∀ c : Ω x,Weyl.kron (use₀) *ᵥ (tile₀).registered = c • (tile₀).registered ↔
      N₀ *ᵥ X₀ = c • X₀)
    (action : N₀ *ᵥ X₀ ≠ 0) :
    ∃ a : (ν₀).A,(ν₀).A.subtype a = (gauge₀) (site₀) * (want₀) (site₀) ∧
      (ν₀).reduce a = Y₀ ⬝ᵥ (N₀ *ᵥ X₀) ∧ ((ν₀).reduce a ≠ 0 ↔ (pass₀) (site₀)) := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  refine heads.siteLetter_expectation_at book x pop bound q u (site₀) (large x) aligned
    (s.occupation () (site₀)) row residue norm (fun idle c => ?_) action
  have matchAt := matchLine c
  obtain ⟨_,_,_,_,_,registered,_⟩ :=
    heads.bookedTile_spec joint book choice live x large occupied s v square packets reads
  rw [registered,heads.bookedOperator_at joint book choice live x large occupied s v square packets pop u]
    at matchAt
  exact (heads.booked_eigenvalue joint book choice live x large occupied s v square pop u idle c).trans
    matchAt

end Holant.Oracle.Modular.TerminalProjectors
