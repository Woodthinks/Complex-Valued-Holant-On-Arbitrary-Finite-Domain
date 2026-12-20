import Holant.ScalarCoverBookedCoefficients
import Holant.ScalarCoverBookedLayout
import Holant.ScalarCoverFilledFibre
import Holant.ResidueTerminalScalar

/-! The coefficients read from the physical joint frame and the
booked solver agree after applying the terminal field embedding.
No division by either of the two contractions is involved. -/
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
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "W" => (model x).model.scan.Selection

variable (orbit : ∀ x,(model x).BookOrbit)

omit [∀ x,Fintype (J x)] in
include orbit in
theorem terminalSectorValue_choice
    (frames : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P) :
    θ x ((S x).terminalSectorValue (algebraMap (K x) (J x))
      (fun c => frames.U ⟨x,c⟩) (fun c => frames.V ⟨x,c⟩) (choice x)) =
      Many.Local.labelledSum (Many.ends (G x)) ((W).J ∘ headAt (Many.ends (G x)))
        (model x).model.placement.plan.mask (heads.choiceTags choice live x) (model x).output := by
  have pick (c : (S x).C) : ∃ i,Data.TerminalAlphabet.select heads.P ⟨x,c⟩ i = choice x c :=
    List.mem_iff_get.mp ((Data.TerminalAlphabet.mem_labels heads.P ⟨x,c⟩ (choice x c)).mpr (live x c))
  choose q hq using pick
  have selected : (fun c => Data.TerminalAlphabet.select heads.P ⟨x,c⟩ (q c)) = choice x := funext hq
  have labels : (fun c => heads.selectedTag ⟨x,c⟩ (q c)) = heads.choiceTags choice live x := by
    funext c
    exact congrArg (heads.tag ⟨x,c⟩) (Subtype.ext (hq c))
  have value := heads.terminalSectorValue_book orbit frames x q
  rw [selected] at value
  exact value.trans (congrArg (fun q => Many.Local.labelledSum (Many.ends (G x))
    ((W).J ∘ headAt (Many.ends (G x))) (model x).model.placement.plan.mask q (model x).output)
    labels)

omit [∀ x,Fintype (J x)] in
include orbit in
theorem terminalSectorValue_unoccupied
    (frames : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P)
    (dead : ¬∀ v,(W).ketAt (heads.bookInput book x) v
      (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0) :
    (S x).terminalSectorValue (algebraMap (K x) (J x))
      (fun c => frames.U ⟨x,c⟩) (fun c => frames.V ⟨x,c⟩) (choice x) = 0 := by
  obtain ⟨v,zero⟩ := not_forall.mp dead
  apply (θ x).injective
  rw [map_zero]
  refine Eq.trans (heads.terminalSectorValue_choice choice live x orbit frames) ?_
  apply (book x).dead_sector_value (heads.choiceTags choice live x) v
  rw [heads.choiceTags_row choice live x v]
  exact not_not.mp zero

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout
local notation "num" => (terminalAxisNumber (model:=model) x)

local instance bookedTerminalAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)

include orbit in
theorem booked_filled_labelledSum :
    θ x ((packets.filled (coeff) x).value) =
      Many.Local.labelledSum (Many.ends (G x)) ((W).J ∘ headAt (Many.ends (G x)))
        (model x).model.placement.plan.mask (heads.choiceTags choice live x) (model x).output :=
  (congrArg (θ x) (heads.booked_filled_value joint book choice live x large occupied packets)).trans
    (heads.terminalSectorValue_choice choice live x orbit joint.sectors)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

local notation "readLine" => (fun i j => (packets.line x i j).map (θ x).toRingHom)
local notation "register" => (heads.bookedRegisterTrace joint book choice live x large occupied s square)
local notation "solver" => (heads.bookedFibre joint book choice live x large occupied s square
  (packets.count x) (readLine))

include orbit in
theorem booked_filled_solver :
    θ x ((packets.filled (coeff) x).value) = s.scalarWeight * (solver).value :=
  (heads.booked_filled_labelledSum joint book choice live x orbit large occupied packets).trans
    (s.labelledSum_physicalFibre (lo) (num)
      (heads.booked_register_range joint book choice live x large occupied s)
      (heads.booked_register_degree joint book choice live x large occupied s square)
      (packets.count x) (readLine))

include orbit in
theorem booked_filled_split :
    θ x ((packets.filled (coeff) x).value) = s.scalarWeight * ((register) * s.pureTrace) :=
  (heads.booked_filled_solver joint book choice live x orbit large occupied s packets square).trans
    (congrArg (s.scalarWeight * ·) (heads.bookedFibre_value joint book choice live x large occupied s
      square (packets.count x) (readLine)))

include orbit in
theorem booked_filled_support :
    (packets.filled (coeff) x).value ≠ 0 ↔ (register) ≠ 0 ∧ s.pureTrace ≠ 0 := by
  have detect (a : J x) : θ x a ≠ 0 ↔ a ≠ 0 :=
    ⟨fun nonzero eq => nonzero ((congrArg (θ x) eq).trans (map_zero _)),
      fun nonzero eq => nonzero ((θ x).injective (eq.trans (map_zero _).symm))⟩
  rw [← detect,heads.booked_filled_split joint book choice live x orbit large occupied s packets square,
    mul_ne_zero_iff,mul_ne_zero_iff]
  exact and_iff_right s.scalarWeight_ne

end Holant.Oracle.Modular.TerminalProjectors
