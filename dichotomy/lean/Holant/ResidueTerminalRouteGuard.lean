import Holant.ResidueTerminalRouteModels
import Holant.MachineTerminalPaired
import Holant.MachineRouteLiveProjector
import Holant.MachineRouteTerminalTables

/-! A terminal page assigns dense numbers only to its actual slots.
Erase the other matrix slots before making route queries. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Many.Restart Pauli Pauli.Sites.Scan
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

def routeCount (_heads : TerminalProjectors (l := l) model scan θ) (w : Head) : ℕ := (scan.fieldPages w.1 (w.2,false)).count

def guardedSlot (w : Head) (j i : Fin d) : Matrix (D × D) (D × D) (J w.1) :=
  if i.val < heads.routeCount w then heads.R w j i else 0

theorem guardedSlot_read (ops : l.RingOps false (fun _ => True) enc) (j i : Fin d) :
    MatRead ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) (fun w => heads.guardedSlot w j i) := by
  let src := (Data.wireIndex S).inspect enc
  let head := Data.scan_head_page scan.code
  have count : Counts src heads.routeCount := Page.read_count head
  have idx : Counts src (fun _ => i.val) := .const _ _
  have test : Tests src (fun w => i.val < heads.routeCount w) := idx.lt count
  intro a b
  refine (Index.Item.choose test (heads.rRead j i a b)
    ((ops.read Sigma.fst (Data.wireIndex S).origin).zero)).cong fun w => ?_
  by_cases h : i.val < heads.routeCount w <;> simp [guardedSlot,h]

theorem slotNumber_lt_count (w : Head) (i : (terminalHead model w).U.L.I) :
    (slotNumber (model := model) w i).val < heads.routeCount w := by
  have read := (scan.comparison w.1 ((Many.ends (G w.1)).symm (w.2,false))).count
  simp only [EvaluationModel.numberedState,Function.comp_apply,Equiv.apply_symm_apply] at read
  change (scan.fieldPages w.1 (w.2,false)).count =
    Fintype.card (terminalHead model w).U.L.I at read
  rw [routeCount,read]
  exact (terminalHead model w).range i

theorem guardedSlot_at (w : Head) (j : Fin d) (i : (terminalHead model w).U.L.I) :
    heads.guardedSlot w j (slotNumber (model := model) w i) =
      heads.R w j (slotNumber (model := model) w i) :=
  ite_eq_left (heads.slotNumber_lt_count w i)

theorem guardedSlot_absent (w : Head) (j i : Fin d)
    (h : ∀ s : (terminalHead model w).U.L.I, slotNumber (model := model) w s ≠ i) :
    heads.guardedSlot w j i = 0 := by
  apply ite_eq_right
  intro hi
  have count := (scan.comparison w.1 ((Many.ends (G w.1)).symm (w.2,false))).count
  simp only [EvaluationModel.numberedState,Function.comp_apply,Equiv.apply_symm_apply] at count
  change heads.routeCount w = Fintype.card (terminalHead model w).U.L.I at count
  let L := terminalHead model w
  let f : L.U.L.I → Fin (Fintype.card L.U.L.I) := fun s => ⟨L.tag s,L.range s⟩
  have inject : Function.Injective f := fun a b he => L.distinct (congrArg Fin.val he)
  have onto : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inject,(Fintype.card_fin _).symm⟩ |>.2
  obtain ⟨s,hs⟩ := onto ⟨i.val,count ▸ hi⟩
  have eq := congrArg Fin.val hs
  exact h s (Fin.ext eq)

theorem guardedSlot_live (w : Head) (j : Cut.Used (heads.P w))
    (i : (terminalHead model w).U.L.I) :
    heads.guardedSlot w j.val (slotNumber (model := model) w i) ≠ 0 := by
  rw [heads.guardedSlot_at]
  let m := (model w.1).model
  let _ : CharP (Ω w.1) m.p := m.characteristic
  have large : d ^ 2 < m.p := (max_lt_iff.mp (max_lt_iff.mp m.conditions.scanBound).2).1
  exact HoldsMatrixSector.nonzero (terminalHead model w).U.L i (heads.tag w j) (heads.matrix w j i) large

def routeTable (x : X) (wire : (S x).C) (j i : Fin d) :
    Matrix (D × D) (D × D) (J x) :=
  heads.guardedSlot ⟨x,wire⟩ j i

theorem routeTable_read (ops : l.RingOps false (fun _ => True) enc) (j i : Fin d) :
    MatRead ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      (fun w => heads.routeTable w.1 w.2 j i) :=
  heads.guardedSlot_read ops j i

/-- The two orientations of a padded formal end are both zero. -/
theorem routeTable_absent (w : Head) (j i : Fin d)
    (h : ∀ s : (terminalHead model w).U.L.I, slotNumber (model := model) w s ≠ i)
    (side : Bool) :
    oriented side (heads.routeTable w.1 w.2 j i) = 0 := by
  rw [routeTable,heads.guardedSlot_absent w j i h]
  cases side <;> simp [oriented]

/-- The numerical anchor exists for every actual numbered sector and
slot, in either wire orientation. -/
theorem routeTable_live (w : Head) (j : Cut.Used (heads.P w))
    (i : (terminalHead model w).U.L.I) (side : Bool) :
    oriented side (heads.routeTable w.1 w.2 j.val (slotNumber (model := model) w i)) ≠ 0 := by
  have live := heads.guardedSlot_live w j i
  cases side with
  | false => exact live
  | true =>
    change (heads.guardedSlot w j.val (slotNumber (model := model) w i))ᵀ ≠ 0
    intro zero
    apply live
    exact Matrix.transpose_injective (zero.trans Matrix.transpose_zero.symm)

theorem routeAnchor_absent (x : X) (s : Oracle.Tour.End ((S x).formalSize d))
    (j : Fin d) (index : Fin (Fintype.card (D × D)) ≃ D × D)
    (h : ∀ i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I,
      slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i ≠ (S x).formalSlot s) :
    Data.routeAnchor heads.routeTable index x s j = none := by
  have absent := heads.routeTable_absent ⟨x,(S x).formalWire s⟩ j ((S x).formalSlot s) h s.2
  have zero : Data.routeProjector heads.routeTable index x s j = 0 := by
    unfold Data.routeProjector Data.formalSlotProjector
    rw [absent]
    rfl
  simp [Data.routeAnchor,zero]

theorem routeAnchor_live (x : X) (s : Oracle.Tour.End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩)) (index : Fin (Fintype.card (D × D)) ≃ D × D)
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (h : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s) :
    (Data.routeAnchor heads.routeTable index x s j.val).isSome = true := by
  have live := heads.routeTable_live ⟨x,(S x).formalWire s⟩ j i s.2
  rw [h] at live
  have nonzero : Data.routeProjector heads.routeTable index x s j.val ≠ 0 := by
    intro zero
    apply live
    ext a b
    have entry := congrFun (congrFun zero (index.symm a)) (index.symm b)
    simpa only [Data.routeProjector,Data.formalSlotProjector,Matrix.submatrix_apply,
      Equiv.apply_symm_apply,Matrix.zero_apply] using entry
  simp [Data.routeAnchor,nonzero]

end Holant.Oracle.Modular.TerminalProjectors
