import Holant.SharedTheorem
import Holant.MachineFibreAxisWitness
import Holant.ExplicitApplication
import Holant.MachineFibreChosenAxis
import Holant.MachineFibreAxisRegister
import Holant.MachineFibreMappedReturn
import Holant.ScalarCoverRegisteredGuide

/-! A registered cycle disjoint from the compact embedding is evaluated in the original integral row of the chosen sector. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Pauli.Route RegisteredCycle
open scoped Classical

variable {X I L Ω D : Type} [Field L] [Field Ω] [Fintype D] [eqD : DecidableEq D]
  {m n t r : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  {A : ActualVisits T G x} {P : Pairing m} {e : Fin m ↪o Fin n}

include P e in
/-- Matrix products use the retained alphabet's equality test. Its choice does
not change the mapped trace. -/
theorem CyclicRouting.registered_mapped_axis (H : A.CyclicRouting P e)
    (num : Fin r ≃ D × D) (j : L →+* Ω) (p : Tour.Path n)
    (live : partialTrace (regroupMap (Y (((A.sector (p.position 0)).submatrix num.symm num.symm).map j) *
      (List.ofFn fun i => (unnumberTransfer num
        (A.transfer (p.position i) (p.position (finRotate _ i)))).map j).prod)) ≠ 0) :
    partialTrace ((A.returnBox p).submatrix (numberedRegroup num) (numberedRegroup num)) ≠ 0 := by
  have same : eqD = Classical.decEq D := Subsingleton.elim _ _
  subst eqD
  exact H.registered_mapped num j p live

end Holant.Oracle.Transfer.ActualVisits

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
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "guide₀" => (heads.pointGuide live₀ bond₀)
local notation "input₀" => (heads.bookInput book)
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "req₀" => (fun q : A => heads.chosenVisit (base q) (pick q))
local notation "edge₀" => (fun q : A => heads.choiceEdge (base q) (pick q) (input₀ (base q)))
local notation "hit₀" => (fun q : A => heads.choiceHit (base q) (pick q) (input₀ (base q)))

open Channel.Filtration.Physical Oracle.Chart.Transfer
variable (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (step : heads.SelectedPureSteps joint (heads.visitNumericalBond joint) selected)
local notation "site₀" => (heads.choiceSite bound joint selected)
local notation "visits₀" => (heads.bookedVisits bound joint book square selected step)
local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun q : A => (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base q)))
local notation "occupied₀" => (heads.active_occupied bound joint book square)
variable (sector₀ : heads.ChoiceSectors bound joint book)
local notation "W₀" => (fun q : A => (model (base q)).model.scan.Selection)
local notation "pos₀" => (fun q : A => siteEnd (model:=model) (base q))
local notation "B₀" => (fun q : A => (model (base q)).model.placement.viewed)
local notation "sheet₀" => (fun q : A => fun _ : Fin (G (base q)).edges => Equiv.refl Unit)
local notation "number₀" => (fun q : A => terminalAxisNumber (model:=model) (base q))
local notation "at₀" => (fun (q : A) (s : ends₀ q) => ((S (base q)).formalIncidence s).1)
open Oracle.Chart.Transfer Oracle.Tour Pauli.Route
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "field₀" => (fun q : A => (θ (base q)).toRingHom)
local notation "occ₀" => (fun q : A => (sector₀ q).occupation)
local notation "T₀" => (fun q : A => (sector₀ q).blocks)
local notation "ν₀" => (fun q : A => (model (base q)).model.place)
local notation "axis₀" => (fun (q : A) e =>
  (⟨(B₀ q).axisMaskU (occ₀ q) (model (base q)).gauge e,
     (B₀ q).axisMaskV (occ₀ q) (model (base q)).gauge e⟩ :
    AxisFrame D ((B₀ q).axisCarrier (occ₀ q) e) (Ω (base q))))
local notation "project₀" => (fun (q : A) s =>
  (((visits₀ q).sector s).submatrix (num).symm (num).symm).map (field₀ q))
local notation "entry₀" => (fun (q : A) s t => (unnumberTransfer num ((visits₀ q).transfer s t)).map (field₀ q))
local notation "pin₀" => (fun q : A => (B₀ q).coverFormalEnd (sheet₀ q) (number₀ q))
/-- Nonvanishing of the retained physical sum for the occupied sector. -/
abbrev ChosenAxisSupport (q : A) : Prop :=
  let sector := sector₀ q
  let n := (model (base q)).model
  let view := n.placement.viewed
  let edge := fun _ : Fin (G (base q)).edges => Equiv.refl Unit
  (∑ y : view.KeptWord edge sector.occupation, ∏ u : Unit × Fin (G (base q)).vertices,
    n.place.reduce (sector.entries.reg u
      (view.keptRow edge sector.occupation sector.compatible n.restart.aligned y u))) ≠ 0

local notation "load₀" => (heads.ChosenAxisSupport bound joint book sector₀)
local notation "embed₀" => (fun q : A => (layout₀ q).pureEmbedding)
local notation "perm₀" => (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D))
local notation "links₀" => (fun (q : A) (s t : ends₀ q) =>
  ∃ a j : (W₀ q).Positions (at₀ q s),
    heads.ChosenAxis bound joint book square selected step sector₀ q s t (at₀ q s) a j)

open ClassicalSum.Cycle

set_option maxHeartbeats 180000 in
shared_theorem chosen_axis_return (q : A) (support : load₀ q)
    (p₀ : Tour.Path ((S (base q)).formalSize d)) (proper : p₀.Proper)
    (outside : (p₀.position 0).1 ∉ Set.range (embed₀ q))
    (links : ∀ i,links₀ q (p₀.position i) (p₀.position (finRotate _ i))) :=
  show partialTrace (((visits₀ q).returnBox p₀).submatrix perm₀ perm₀) ≠ 0 from by
    with_unfolding_all
      exact apply_raw%
        ((heads.bookedRouting bound joint book square selected step q).registered_mapped_axis num (field₀ q) p₀)
        (apply_raw%
          ((B₀ q).registered_axis_of_visits (Ω := Unit) (f := heads.bookInput book (base q)))
          (sheet₀ q) (occ₀ q) (sector₀ q).compatible
          (model (base q)).model.restart.aligned (T₀ q)
          (Ω (base q)) (inferInstance : Field (Ω (base q))) (ν₀ q)
          ((S (base q)).formalSize d) (axis₀ q) (project₀ q) (entry₀ q)
          (inferInstance : Fintype Unit) (inferInstance : DecidableEq Unit)
          (bookEntries D b M N) (book (base q)).table (sector₀ q).entries (number₀ q) p₀
          proper (fun i => ((),at₀ q (p₀.position i))) support links
          (fun a enter => heads.chosen_sector_kept bound joint book square sector₀ q
            (at₀ q (p₀.position 0)) a (p₀.position 0) enter outside))

end Holant.Oracle.Modular.TerminalProjectors
