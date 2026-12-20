import Holant.MachineTerminalFramedGrid
import Holant.ResidueScanMachine

/-! Recover each physical sector and its matrix-slot tables once from
the terminal scan, retaining their exact geometric labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular
open Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent Matrix Channel
open Many.Restart Pauli Pauli.Sites.Scan EmpiricalScan.NormalModel.Playback
open Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

/-- The loaded instance, indexed by the very same graph and residue tape. -/
abbrev terminalData (T : Integral.Model F) (G : X → Instance F)
    (ρ : ∀ x,AdjoinRoot T.poly →+* K x) (e : Oracle.Index K) (i₀ : D)
    (z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State) (x : X) :=
  Data.loadState (start T (ρ x) (e.slot x) i₀ (G x)) (z x)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Head" => Data.HeadRequest S

variable (model : ∀ x, EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
  (E := E) (z x).2)

abbrev terminalHead (w : Head) :=
  (model w.1).model.scan.terminal.slot ((Many.ends (G w.1)).symm (w.2,false))

abbrev terminalFrame (w : Head) :=
  (model w.1).playback.frame (model w.1).gauge ((Many.ends (G w.1)).symm (w.2,false))

structure TerminalProjectors (scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model)
    (θ : ∀ x,J x →ₐ[K x] Ω x) where
  P : ∀ w : Head, Fin d → Matrix D D (J w.1)
  R : ∀ w : Head, Fin d → Fin d → Matrix (D × D) (D × D) (J w.1)
  tag : ∀ w : Head,Cut.Used (P w) ≃ (terminalHead model w).U.J
  pRead : ∀ j, MatRead ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) (fun w => P w j)
  rRead : ∀ j i, MatRead ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) (fun w => R w j i)
  padded : ∀ w,Cut.Padded (P w)
  scalar : ∀ w j, (terminalFrame model w).numeric.Holds (model w.1).model.place (θ w.1).toRingHom
    (Controlled.conj (terminalFrame model w).source.g ((terminalHead model w).U.E (tag w j))) (P w j.val)
  matrix : ∀ w j i, (terminalFrame model w).HoldsMatrixSector (model w.1).model.place (θ w.1).toRingHom
    ((terminalHead model w).U.L.matrixSector i (tag w j))
    (R w j.val ⟨(terminalHead model w).tag i,(terminalHead model w).bounded i⟩)
  total : ∀ w : Head, (∑ j,P w j) = (scan.active w.1 (w.2,false)).map (algebraMap (K w.1) (J w.1))

omit [DecidableEq D] [Nonempty D] in
private theorem gridSizes {J : Type} [Fintype J] {E : J → Channel.Op D}
    (L : Slot.Grid E) (j : J) (i : L.I) :
    Fintype.card (Slot.rest (L.T j) i) ≤ d ∧ Fintype.card (L.T j i × L.T j i) ≤ d ^ 2 := by
  have whole := Matrix.rank_mul_le_right (L.position i j)ᴴ (L.position i j)
  rw [L.position_iso i j,Matrix.rank_one] at whole
  have h := whole.trans (Matrix.rank_le_card_height (L.position i j))
  rw [Fintype.card_prod] at h
  have left : 0 < Fintype.card (L.T j i) := Fintype.card_pos
  have right : 0 < Fintype.card (Slot.rest (L.T j) i) := Fintype.card_pos
  exact ⟨(Nat.le_mul_of_pos_left _ left).trans h,by
    rw [Fintype.card_prod,pow_two]
    have k := (Nat.le_mul_of_pos_right _ right).trans h
    exact Nat.mul_le_mul k k⟩

theorem TerminalScan.read_heads
    (scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model)
    (extension : Extension.Indexed enc e l) (θ : ∀ x,J x →ₐ[K x] Ω x)
    (degree : ∀ x,(d).factorial ∣ Module.finrank (K x) (J x)) :
    Nonempty (TerminalProjectors (l := l) model scan θ) := by
  let ν (w : Head) := (model w.1).model.place
  let a (w : Head) := terminalFrame model w
  let P₀ (w : Head) := terminalHead model w
  let viewIso (w : Head) : (a w).source.Isometry := rfl
  let EE (w : Head) j := Controlled.conj (a w).source.g ((P₀ w).U.E j)
  let GG (w : Head) := (P₀ w).U.L.inChart (a w).source (viewIso w)
  let tagSlot (w : Head) (i : (GG w).I) : Fin d := ⟨(P₀ w).tag i,(P₀ w).bounded i⟩
  let prime (w : Head) := (model w.1).model.p
  let _ (w : Head) : CharP (Ω w.1) (prime w) := (model w.1).model.characteristic
  let _ (w : Head) : Algebra (S w.1).K (Ω w.1) := inferInstanceAs (Algebra (K w.1) (Ω w.1))
  let _ (w : Head) : Algebra (S w.1).K (J w.1) := inferInstanceAs (Algebra (K w.1) (J w.1))
  have place (w : Head) : Fintype.card (P₀ w).U.J ≤ d := (P₀ w).U.size
  have cut (w : Head) : Conditional.Sectors (EE w) := (viewIso w).sectors (P₀ w).U.panel.sectors
  have char (w : Head) : d < prime w := (max_lt_iff.mp (model w.1).model.conditions.bound).1
  have char2 (w : Head) : d^2 < prime w :=
    (max_lt_iff.mp (max_lt_iff.mp (model w.1).model.conditions.scanBound).2).1
  have copy (w : Head) :
      ((a w).numeric.pair (a w).numeric).Holds (ν w) (algebraMap (K w.1) (Ω w.1))
        ((GG w).gate ∅) (scan.fieldPages w.1 (w.2,false)).copy := by
    have h := (scan.comparison w.1 ((Many.ends (G w.1)).symm (w.2,false))).copy
    have gate : (GG w).gate ∅ =
        Controlled.conj ((a w).source.pair (a w).source).g ((P₀ w).U.L.gate ∅) :=
      (P₀ w).U.L.inChart_gate (a w).source (viewIso w) ∅
    rw [gate]
    simp only [EvaluationModel.numberedState,Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h
  have cell (w : Head) (i : (GG w).I) :
      ((a w).numeric.pair (a w).numeric).Holds (ν w) (algebraMap (K w.1) (Ω w.1))
        ((GG w).gate {i}) ((scan.fieldPages w.1 (w.2,false)).cell (tagSlot w i)) := by
    have h := (scan.comparison w.1 ((Many.ends (G w.1)).symm (w.2,false))).cell i (tagSlot w i) rfl
    have gate : (GG w).gate {i} =
        Controlled.conj ((a w).source.pair (a w).source).g ((P₀ w).U.L.gate {i}) :=
      (P₀ w).U.L.inChart_gate (a w).source (viewIso w) {i}
    rw [gate]
    simp only [EvaluationModel.numberedState,Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h
  have lift (w : Head) (j : (P₀ w).U.J) : ∃ T, Along (ν w) (EE w j) T := by
    obtain ⟨T,hT,_⟩ := copy w
    rw [Slot.Grid.empty] at hT
    obtain ⟨U,_,eq,_⟩ := copy_specialize (char w) (cut w) hT
    exact ⟨U j,eq j⟩
  have unit (w : Head) (n : ℕ) (h₀ : 0 < n) (h₁ : n < prime w) : (n : Ω w.1) ≠ 0 :=
    fun h => h₁.not_ge (Nat.le_of_dvd h₀ ((CharP.cast_eq_zero_iff (Ω w.1) (prime w) n).mp h))
  obtain ⟨P,R,tags,rP,rR,padded,name,slots⟩ := Data.read_terminal_head_data
    (extension.read Sigma.fst ((Data.wireIndex S).origin))
    (fun w : Head => θ w.1) (G := GG) tagSlot place (fun w => degree w.1) char cut scan.code
    copy cell lift
    (fun w j i => unit w _ Fintype.card_pos ((gridSizes (GG w) j i).1.trans_lt (char w)))
    (fun w j i => unit w _ Fintype.card_pos ((gridSizes (GG w) j i).2.trans_lt (char2 w)))
  refine ⟨⟨P,R,tags,rP,rR,padded,name,?_,?_⟩⟩
  · intro w j i
    have h := slots w j i
    rw [(P₀ w).U.L.inChart_matrixSector _ _ (P₀ w).U.panel.sectors] at h
    exact h
  · intro w
    let r := (Many.ends (G w.1)).symm (w.2,false)
    have old := (model w.1).initial_reads (scan.active w.1) (scan.active_range w.1) r
    obtain ⟨T,hT,eT⟩ := old
    have read : (a w).numeric.Holds (ν w) (θ w.1).toRingHom
        (Controlled.conj (a w).source.g ((model w.1).model.restart.sites.active r))
        ((scan.active w.1 (w.2,false)).map (algebraMap (K w.1) (J w.1))) := by
      refine ⟨T,hT,?_⟩
      rw [Matrix.map_map]
      exact (Matrix.ext fun i j => (θ w.1).commutes _).trans
        (by simp only [EvaluationModel.portActive,r,Equiv.apply_symm_apply] at eT; exact eT)
    apply BasisMap.terminal_total (E := EE w) (tags w) (name w) _ read
    simp only [EE,Controlled.conj,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [(P₀ w).U.panel.total]

end Holant.Oracle.Modular
