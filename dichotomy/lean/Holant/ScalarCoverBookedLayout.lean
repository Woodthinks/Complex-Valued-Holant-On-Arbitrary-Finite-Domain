import Holant.ScalarCoverBookedGeometry
import Holant.ScalarCoverNativeRegister
import Holant.ScalarCoverNativeSectors
import Holant.ScalarCoverTerminalLayout
import Holant.ResidueTerminalBookLayout

/-! The real occupied book supplies the carrier, register and scalar
identifications for the numerical joint layout of the same choice. -/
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

local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
local notation "W" => (model x).model.scan.Selection

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout
local notation "num" => (terminalAxisNumber (model:=model) x)

local notation "support" => (heads.booked_register_range joint book choice live x large occupied s)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

local notation "degree" => (heads.booked_register_degree joint book choice live x large occupied s square)

def bookedRegisterTrace : Ω x := s.registerTrace (lo) (num) (support) (degree)

variable (count : ((terminalData T G ρ e i₀ z) x).C × Fin (Fintype.card D) → ℕ)
  (line : ∀ i,Fin (count (((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied x).layout).registeredPlace i)) → Relay.Label (Fin (((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied x).layout).regDegree i)) (Ω x))

abbrev bookedFibre := s.physicalFibre (lo) (num) (support) (degree) count line

theorem bookedFibre_value :
    (heads.bookedFibre joint book choice live x large occupied s square count line).value =
      heads.bookedRegisterTrace joint book choice live x large occupied s square * s.pureTrace :=
  s.physicalFibre_value (lo) (num) (support) (degree) count line

include line in
theorem labelledSum_booked :
    Many.Local.labelledSum (Many.ends (G x)) ((W).J ∘ headAt (Many.ends (G x)))
      (model x).model.placement.plan.mask (heads.choiceTags choice live x) (model x).output =
        s.scalarWeight * (heads.bookedRegisterTrace joint book choice live x large occupied s square *
          s.pureTrace) :=
  s.labelledSum_physical (lo) (num) (support) (degree) count line

end Holant.Oracle.Modular.TerminalProjectors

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
  {b : ℕ} {M N : FiniteForm.Menu} {R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
local notation "W" => (model x).model.scan.Selection

theorem bookedSector_iff_occupied :
    Nonempty (heads.BookedSector book choice live x) ↔
      ∀ v,(W).ketAt (heads.bookInput book x) v (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0 := by
  constructor
  · rintro ⟨s⟩
    exact heads.bookedSector_occupied book choice live x s
  · intro occupied
    rcases (book x).native_sector_cases (sheet) (heads.choiceTags choice live x) with
      ⟨⟨v,dead⟩,_⟩ | sector
    · rw [heads.choiceTags_row choice live x v] at dead
      exact (occupied v dead).elim
    · exact sector

end Holant.Oracle.Modular.TerminalProjectors
