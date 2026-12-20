import Holant.ScalarCoverTerminalAxis
import Holant.ResidueTerminalChoiceLayout

/-! The physical register book lists exactly the retained axes. Pure
axes and padded positions are disjoint, even for one-dimensional slots. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (large : ∀ x,Fintype.card D < p x)
  (f : ∀ x v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
  (hf : ∀ x,(model x).model.scan.Selection.Flat (f x))
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (f x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (edge : Fin (G x).edges → Equiv.Perm Unit)
  (occ : Unit → ∀ v,Occupied (model x).model.scan.Selection (f x) v)
  (row : ∀ v,(occ () v).val = heads.choiceLocalRow x (choice x) (live x) v)

local notation "number" => (terminalAxisNumber (model:=model) x)
local notation "bond" => (heads.choiceJointLayout joint choice live large f hf occupied x)
local notation "layout" => (heads.choiceJointLayout joint choice live large f hf occupied x).layout

theorem choiceJointLayout_retained (i : Fin ((S x).formalSize d)) :
    (layout).retained i ↔ 0 < Data.formalJointDegree joint choice live x i ∧
      heads.choiceHit x (choice x) (f x) (i,false) :=
  heads.choiceBondLayout_retained x (choice x) (f x) (hf x) (Data.formalJointDegree joint choice live x)
    (fun _ _ h => heads.choiceEdge_degree_positive joint choice live large x (f x) h)
    (heads.choiceEdge_mate_of_occupied x (choice x) (f x) (Data.formalJointDegree joint choice live x)
      (hf x) (live x) (occupied x) (heads.choicePoint_present_of_degree joint choice live large x)) i

theorem choiceJointLayout_pure (i : Fin ((S x).formalSize d)) :
    (layout).pure i ↔ 0 < Data.formalJointDegree joint choice live x i ∧
      ¬heads.choiceHit x (choice x) (f x) (i,false) := by
  constructor
  · rintro ⟨t,first,absent,_⟩
    exact ⟨heads.choiceEdge_degree_positive joint choice live large x (f x) first,absent⟩
  · rintro ⟨positive,absent⟩
    change (bond).IsPure i
    by_contra notPure
    have retained : (layout).retained i := ⟨positive,notPure⟩
    exact absent ((heads.choiceJointLayout_retained joint choice live x large f hf occupied i).mp retained).2

include row in
theorem terminalAxis_kept (w : TerminalAxis (model:=model) x) :
    (B).axisRetained edge occ w ↔ (layout).retained ((number) w) := by
  rw [heads.choiceJointLayout_retained joint choice live x large f hf occupied]
  have positive := (heads.terminalAxisNumber_range joint choice live x large ((number) w)).mp ⟨w,rfl⟩
  exact (heads.axisRetained_iff_choiceHit choice live x edge occ row w).trans
    (and_iff_right positive).symm

include row in
theorem terminalAxis_pure (w : TerminalAxis (model:=model) x) :
    ¬(B).axisRetained edge occ w ↔ (layout).pure ((number) w) := by
  rw [heads.choiceJointLayout_pure joint choice live x large f hf occupied]
  have positive := (heads.terminalAxisNumber_range joint choice live x large ((number) w)).mp ⟨w,rfl⟩
  exact (not_congr (heads.axisRetained_iff_choiceHit choice live x edge occ row w)).trans
    (and_iff_right positive).symm

include row in
theorem terminalAxis_register_range (i : Fin ((S x).formalSize d)) :
    i ∈ Set.range ((B).formalRetained edge occ (number)) ↔ (layout).retained i := by
  constructor
  · rintro ⟨w,rfl⟩
    exact (heads.terminalAxis_kept joint choice live x large f hf occupied edge occ row w.val).mp w.property
  · intro hit
    obtain ⟨w,rfl⟩ := (heads.terminalAxisNumber_range joint choice live x large i).mpr
      ((layout).retained_pos i hit)
    exact ⟨⟨w,(heads.terminalAxis_kept joint choice live x large f hf occupied edge occ row w).mpr hit⟩,rfl⟩

def terminalPureNumber : (B).PureWire edge occ ↪ Fin ((S x).formalSize d) :=
  ⟨fun w => (number) w.val,fun _ _ eq => Subtype.ext ((number).injective eq)⟩

include row in
theorem terminalAxis_pure_range (i : Fin ((S x).formalSize d)) :
    i ∈ Set.range (terminalPureNumber (model:=model) x f edge occ) ↔ (layout).pure i := by
  constructor
  · rintro ⟨w,rfl⟩
    exact (heads.terminalAxis_pure joint choice live x large f hf occupied edge occ row w.val).mp w.property
  · intro pure
    have positive := ((heads.choiceJointLayout_pure joint choice live x large f hf occupied i).mp pure).1
    obtain ⟨w,rfl⟩ := (heads.terminalAxisNumber_range joint choice live x large i).mpr positive
    exact ⟨⟨w,(heads.terminalAxis_pure joint choice live x large f hf occupied edge occ row w).mpr pure⟩,rfl⟩

theorem terminalAxis_carrier [∀ x,CharP (Ω x) (p x)]
    (square : ∀ x,d ^ 2 < p x)
    (labels : ∀ c : (S x).C,(B).coverSector occ ((),c) =
      heads.tag ⟨x,c⟩ ⟨choice x c,live x c⟩) (w : TerminalAxis (model:=model) x) :
    Fintype.card ((B).axisCarrier occ w) = (layout).degree ((number) w) := by
  rcases w with ⟨⟨⟨⟩,c⟩,i⟩
  have read := congrArg (fun j => @Fintype.card _ ((terminalHead model ⟨x,c⟩).U.L.dim j i)) (labels c)
  exact read.trans (heads.terminalAxisNumber_degree joint choice live x square ⟨((),c),i⟩).symm

end Holant.Oracle.Modular.TerminalProjectors
