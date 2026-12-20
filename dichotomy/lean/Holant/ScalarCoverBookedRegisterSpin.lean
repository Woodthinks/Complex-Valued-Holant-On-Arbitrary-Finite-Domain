import Holant.ScalarCoverBookedPorts
import Holant.ScalarCoverTileOrder

/-! The occupied row has exactly the spin alphabets used by the
physical register incidence and the two endpoints of each pure pair.
The register uses the same numbering as its global contraction. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private theorem read_cast {I : Type} {A : I → Type} (y : ∀ i,A i) {i j : I} (eq : i = j) :
    (Equiv.cast (congrArg A eq)).symm (y j) = y i := by
  subst j
  rfl

private theorem register_of_end {D : Type} {d : Data D} {a : ℕ}
    (L : Data.PhysicalLayout d a) (v : Fin d.nodes.entries.length)
    (j : Fin (L.regArity v)) {i : Fin L.regBook.entries.length} {s : Bool}
    {w : Fin (d.formalSize a)}
    (first : (L.regBook.order.symm i).val = w)
    (read : (w,s) = (L.regTip v j).val) : (i,s) = L.regAddress v j := by
  have firstSlot := congrArg Prod.fst read
  have side := congrArg Prod.snd read
  refine Prod.ext ?_ side
  apply L.regBook.order.symm.injective
  change L.regBook.order.symm i =
    L.regBook.order.symm (L.regBook.order ⟨(L.regTip v j).val.1,(L.regTip v j).property.1⟩)
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (first.trans firstSlot)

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

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)
local notation "tip₀" => (siteEnd (model:=model) x (site₀))
local notation "block₀" => (s.blocks (u₀))
local notation "keep₀" => (retained s.occupation (u₀))
local notation "pairs₀" => ((block₀).ready.LeftOut (keep₀))
local notation "tips₀" => (fun (j : (pairs₀)) (side : Bool) =>
  (tip₀) ((block₀).ready.tip j.val side))

local notation "support" => (heads.booked_register_range joint book choice live x large occupied s)
local notation "idx" => (s.registerIndex (lo) (num) (support))
local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "pp" => (heads.bookedPurePortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)
local notation "ar" => ((model x).model.restart.aligned)
local notation "numbered" => ((B).numberedRetainedEnds (sheet) s.occupation s.compatible (ar) (idx))

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))
local notation "pSpin" => (fun b j => Fin ((lo).pureDegree ((lo).pureAddress v j b).1))
local notation "pureTip" => (fun j b => (block₀).ready.tip ((pp).index j).val
  (Data.PhysicalLayout.turn ((pp).first j) b))

theorem booked_register_address (j : Fin ((lo).regArity v)) :
    (numbered) ⟨(u₀),(rr).index j⟩ = (lo).regAddress v j := by
  let i := (rr).index j
  let t := (B).fibreKeptEnds (sheet) s.occupation s.compatible (ar) ⟨(u₀),i⟩
  have read : ((num) t.1.val,t.2) = (tip₀) i.val :=
    Prod.ext (congrArg (num) ((B).keptArg_index (sheet) s.occupation s.compatible (ar) (u₀) i)) rfl
  have seen := read.trans ((rr).ends j)
  have wire : ((lo).regBook.order.symm ((idx) t.1)).val = (num) t.1.val :=
    (lo).regBook_number ((B).formalRetained (sheet) s.occupation (num)) (support)
      (s.register_count (lo) (num) (support)) t.1
  exact register_of_end (lo) v j (i:=(idx) t.1) (s:=t.2) (w:=(num) t.1.val) wire seen

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)
local notation "degree₀" => (heads.booked_register_degree joint book choice live x large occupied s square)
local notation "spins" => (s.registerSpin (lo) (num) (support) (degree₀))

def bookedRegSpin (j : Fin ((lo).regArity v)) :
    (row₀) ((rr).index j).val ≃ (rSpin) j :=
  let i := (rr).index j
  let k := ((numbered) ⟨(u₀),i⟩).1
  let eq := congrArg Prod.fst (heads.booked_register_address joint book choice live x large occupied s v j)
  ((B).numberedRetainedRead (sheet) s.occupation s.compatible (ar) (idx) (u₀) i).symm.trans
    (((spins) k).trans (Equiv.cast (congrArg (fun n => Fin ((lo).regDegree n)) eq)))

include square in
theorem bookedRegSpin_read (j : Fin ((lo).regArity v)) (y : ∀ i,Fin ((lo).regDegree i)) :
    let i := (rr).index j
    let k := ((numbered) ⟨(u₀),i⟩).1
    (heads.bookedRegSpin joint book choice live x large occupied s v square j).symm
      (y ((lo).regAddress v j).1) =
        (B).numberedRetainedRead (sheet) s.occupation s.compatible (ar) (idx) (u₀) i
          (((spins) k).symm (y k)) := by
  let i := (rr).index j
  let k := ((numbered) ⟨(u₀),i⟩).1
  let eq := congrArg Prod.fst (heads.booked_register_address joint book choice live x large occupied s v j)
  exact congrArg ((B).numberedRetainedRead (sheet) s.occupation s.compatible (ar) (idx) (u₀) i)
    (congrArg ((spins) k).symm (read_cast y eq))


end Holant.Oracle.Modular.TerminalProjectors
