import Holant.MachineFibrePhysicalNames
import Holant.ScalarCoverChoiceLayout
import Holant.ScalarCoverBookedPorts
import Holant.MachineFibrePureCycles
import Holant.ProofSharing

/-! An actual choice identifies the same local row at every visit. An end outside the compact embedding is retained. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)
local notation "layout₀" => (heads.activeLayout bound joint book square)

open Oracle.Transfer
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "req₀" => (fun q : A => heads.chosenVisit (base q) (pick q))

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun q : A => (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base q)))
local notation "occupied₀" => (heads.active_occupied bound joint book square)
/-- The row and transport arguments are valid for every sector with these physical labels. -/
abbrev ChoiceSectors := ∀ q : A,(proj₀).BookedSector books₀ pick actual₀ q

variable (sector₀ : heads.ChoiceSectors bound joint book)
local notation "W₀" => (fun q : A => (model (base q)).model.scan.Selection)
local notation "pos₀" => (fun q : A => siteEnd (model:=model) (base q))
local notation "B₀" => (fun q : A => (model (base q)).model.placement.viewed)
local notation "sheet₀" => (fun q : A => fun _ : Fin (G (base q)).edges => Equiv.refl Unit)
local notation "number₀" => (fun q : A => terminalAxisNumber (model:=model) (base q))
local notation "at₀" => (fun (q : A) (s : ends₀ q) => ((S (base q)).formalIncidence s).1)

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem chosen_sector_row (q : A) (v : Fin (G (base q)).vertices) :
    ((sector₀ q).occupation () v).val =
      heads.choiceLocalRow (base q) (pick q) (actual₀ q) v :=
  (proj₀).bookedSector_row books₀ pick actual₀ q (sector₀ q) v

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem chosen_trace_row (q : A) (s t : ends₀ q) (row : (W₀ q).LabelsAt (at₀ q s))
    (labels : (heads.visitPhysicalRows (req₀ q s t) row).val = (req₀ q s t).labels) :
    ((sector₀ q).occupation () (at₀ q s)).val = row := by
  refine (heads.chosen_sector_row bound joint book sector₀ q (at₀ q s)).trans ?_
  exact (heads.visitPhysicalRows (req₀ q s t)).injective (Subtype.ext
    ((heads.chosen_physical_labels (base q) (pick q) (actual₀ q) s t).trans labels.symm))

/-- The site address uses only the chosen input's incidence and axis. -/
private theorem siteEnd_at_origin {Y : Type} (r : Y → X) (y : Y)
    (v : Fin (G (r y)).vertices) (a : (model (r y)).model.scan.Selection.Positions v) :
    siteEnd (T:=T) (G:=fun y => G (r y)) (K:=fun y => K (r y)) (Ω:=fun y => Ω (r y))
      (ρ:=fun y => ρ (r y)) (e:=e.pull r) (i₀:=i₀) (z:=fun y => z (r y))
      (model:=fun y => model (r y)) y v a = siteEnd (model:=model) (r y) v a := by
  as_shared_lemma =>
    apply Prod.ext <;> rfl

set_option maxHeartbeats 110000 in
omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
private theorem chosen_position_pure (q : A) (v : Fin (G (base q)).vertices)
    (a : (W₀ q).Positions v) (h : a ∉ retained (sector₀ q).occupation ((),v)) :
    (layout₀ q).pure (pos₀ q v a).1 := by
  as_shared_lemma =>
    have pure := ((proj₀).booked_position_pure (p := fun q : A => p (base q))
      joint₀ books₀ pick actual₀ q large₀ occupied₀ (sector₀ q) v a).mp h
    exact (congrArg (fun t : ends₀ q => (layout₀ q).pure t.1)
      (siteEnd_at_origin (model := model) base q v a)).mp pure

set_option maxHeartbeats 110000 in
omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem chosen_sector_kept (q : A) (v : Fin (G (base q)).vertices)
    (a : (W₀ q).Positions v) (s : ends₀ q)
    (enter : (B₀ q).coverFormalEnd (sheet₀ q) (number₀ q) ⟨((),v),a⟩ = s)
    (outside : s.1 ∉ Set.range (layout₀ q).pureEmbedding) :
    a ∈ retained (sector₀ q).occupation ((),v) := by
  by_contra h
  have pure := heads.chosen_position_pure bound joint book square sector₀ q v a h
  have eq : pos₀ q v a = s :=
    (terminalAxisNumber_end (model:=model) (base q) (sheet₀ q) ⟨((),v),a⟩).symm.trans enter
  apply outside
  exact (congrArg (fun t : ends₀ q => t.1 ∈ Set.range (layout₀ q).pureEmbedding) eq).mp
    (((layout₀ q).pureEmbedding_range _).mpr pure)

end Holant.Oracle.Modular.TerminalProjectors
