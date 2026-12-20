import Holant.MachineRegisteredTrialTransport
import Holant.ResidueTerminalVisitNumericalBond
import Holant.ResidueTerminalVisitBondCompare
import Holant.ResidueTerminalBookPhysicalBlock
import Holant.ResidueTerminalPhysicalRequestLive
import Holant.ResidueTerminalVisitPhysicalActive
import Holant.ResidueTerminalBookLayout

/-! The machine bond decision on a physical visit agrees with the
actual selected local row, and therefore reads the physical fibre layout. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

open Oracle.Transfer UniformNormalMenus

variable (book : ∀ x,NormalBook (model x).model) (x : X)
local notation "W" => (model x).model.scan.Selection
local notation "f" => (model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local instance bondNumericalAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

set_option maxHeartbeats 580000 in
omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_bond_match (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (c : ℂ) (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1)
    (large : d ^ 2 < p x) :
    heads.visitNumericalBond joint (heads.physicalVisitRequest x u a j) ↔
      ready.Bond ⟨u.1.2,u.2.2⟩ j := by
  let i : (W).Positions u.1.1 := ⟨u.1.2,u.2.2⟩
  let q := heads.physicalVisitRequest x u a j
  by_cases different : i ≠ j
  · have occupied : (W).ketAt f u.1.1 a ≠ 0 := by
      intro zero
      exact Change.ready_live ready (by rw [zero,smul_zero])
    have live : heads.visitCompressedLive joint q :=
      (heads.physicalVisitRequest_live_iff joint book x u a j).mpr occupied
    have sectors : heads.visitPortSectorsLive q := heads.physicalVisitRequest_live x u a j
    let u' : (W).Point := (W).point u.1.1 a i
    have requestEq : heads.physicalVisitRequest x u' a j = q := rfl
    have active : heads.visitActive q := by
      rw [← requestEq]
      exact heads.physicalVisitRequest_active x u' a j rfl different
    let current : heads.ActiveLiveVisit := ⟨⟨q,sectors⟩,active⟩
    let shape := heads.visitFullShape joint current
    let branch : VisitBranch.Input heads joint shape := ⟨current,rfl⟩

    let v := ((S x).formalIncidence q.start).1
    have hv : v = u.1.1 := by
      change ((S x).formalIncidence (routeFormalEnd (model := model) x ⟨u.1,u.2.2⟩)).1 = u.1.1
      rw [routeFormalEnd_incidence]
    let a' : (W).LabelsAt v := hv.symm ▸ a
    let i' : (W).Positions v := hv.symm ▸ i
    let j' : (W).Positions v := hv.symm ▸ j
    have labels : (heads.visitPhysicalRows q a').val = q.labels :=
      transport_row_value (A := (W).LabelsAt) (B := fun v => ports (G x) v → Fin d)
        (fun v b => (heads.localLabels x v b).val) hv a
    have diff' : i' ≠ j' := transport_position_ne (A := (W).Positions) hv different
    let position := fun (v : Fin (G x).vertices) (r : (W).Positions v) =>
      routeFormalEnd (model := model) x ⟨⟨v,r.1⟩,r.2⟩
    have start : q.start = position v i' :=
      (transport_position_value (A := (W).Positions) position hv i).symm
    have finish : Data.formalFlip q.finish = position v j' :=
      (heads.physicalVisitRequest_exit x u a j).trans
        (transport_position_value (A := (W).Positions) position hv j).symm
    let occ' : Pauli.Sites.Selection.Plan.Viewed.Occupied W f v :=
      ⟨a',(heads.visit_compressed_live_iff_physical joint book q a' labels).mp live⟩
    let block : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model x).model.scan.diagonal)
        (F := (model x).model.placement.slots) («f» := f) v a' := (book x).physicalBlock v occ'
    have compared := VisitBranch.numericalBond_iff_physical_actual heads joint shape branch book a' labels
      large live i' j' diff' start finish block
    let rowNE : ∀ z,Nonempty ((W).Row v a' z) := fun z => ((W).grids v z.1).live (a' z.1) z.2
    let rowEq : ∀ z,DecidableEq ((W).Row v a' z) := fun z => ((W).grids v z.1).eq (a' z.1) z.2
    let rowFin : ∀ z,Fintype ((W).Row v a' z) := fun z => ((W).grids v z.1).dim (a' z.1) z.2
    have br := @Change.CutProfile.ready ((W).Positions v) D _ _ ((W).Row v a') rowFin rowEq rowNE _ _ _ block
    have moved := (W).transport_row_bond f hv a i j ready br
    exact compared.trans moved
  · have eq : i = j := of_not_not different
    subst j
    have noBond : ¬ready.Bond i i := fun h => h.2.1 rfl
    have none : ¬heads.visitNumericalBond joint q := by
      rintro ⟨_,active,_⟩
      exact active.1.2 (heads.physicalVisitRequest_exit x u a i).symm
    exact iff_of_false none noBond

omit [(x : X) → Fintype (J x)] in
theorem choiceJointLayout_reads_numerical
    (choice : ∀ x,(S x).C → Fin d) (choiceLive : ∀ x w,heads.P ⟨x,w⟩ (choice x w) ≠ 0)
    (large : ∀ x,d ^ 2 < p x)
    (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
      (heads.choiceLocalRow x (choice x) (choiceLive x) v) ≠ 0)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice) :
    Data.BondLayout.Reads enc (heads.choiceJointLayout joint choice choiceLive
      (fun x => (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large x))
      (heads.bookInput book) (heads.bookInput_flat book) occupied) := by
  apply heads.choiceJointLayout_reads_book joint book choice choiceLive
    (fun x => (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large x)) occupied data ops extension arity
    (heads.visitNumericalBond joint) (heads.visit_numerical_bond_read joint data ops extension arity) choiceRead
  intro x u a c ready j
  exact heads.physicalVisitRequest_bond_match joint book x u a c ready j (large x)

end Holant.Oracle.Modular.TerminalProjectors
