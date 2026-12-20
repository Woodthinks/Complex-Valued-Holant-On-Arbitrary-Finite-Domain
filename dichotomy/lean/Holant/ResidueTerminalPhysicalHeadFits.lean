import Holant.ResidueTerminalRouteGuard
import Holant.ResidueTerminalMaskSourceFits
import Holant.ResidueTerminalMaskFrame
import Holant.MachineTerminalJointSpecialize

/-! The physical mask columns form the actual terminal joint frame in
the common residue field, with all geometric slot projectors. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Descent Channel.Filtration.Controlled
open scoped Classical

variable {D A k : Type} [Fintype D] [DecidableEq D] [Fintype A] [Field k] (ν : Place k)

omit [Fintype D] [Fintype A] in
theorem coordinate_inclusion (e : A ↪ D) : Along ν (inc ℂ e) (inc k e) := by
  let U : Matrix D A ν.A := fun a b => if a = e b then 1 else 0
  refine ⟨U,?_,?_⟩
  · ext a b
    change (↑(U a b) : ℂ) = _
    by_cases h : a = e b <;> simp [U,inc,h]
  · ext a b
    change ν.reduce (U a b) = _
    by_cases h : a = e b <;> simp [U,inc,h]

omit [Fintype D] [Fintype A] in
theorem coordinate_restriction (e : A ↪ D) : Along ν (inc ℂ e)ᵀ (inc k e)ᵀ := by
  obtain ⟨U,hU,hV⟩ := coordinate_inclusion ν e
  exact ⟨Uᵀ,congrArg Matrix.transpose hU,
    congrArg Matrix.transpose hV⟩

end Holant.Oracle.Chart.Transfer.Along

namespace Holant.Oracle.Chart.JointFrame

theorem Fits.redecide {D A I K : Type} [Fintype D] [Fintype A] [Field K]
    {d₀ d₁ : DecidableEq A} {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
    {C : I → Matrix (A × A) (A × A) K} {U : Matrix D A K} {V : Matrix A D K}
    (h : @Fits D A I K _ _ _ d₀ P Q C U V) : @Fits D A I K _ _ _ d₁ P Q C U V := by
  cases Subsingleton.elim d₀ d₁
  exact h

theorem Fits.push {D A I K : Type} [Fintype D] [DecidableEq D] [Fintype A] [Field K]
    [DecidableEq A] {P P' : Matrix D D K} {Q Q' : I → Matrix (D × D) (D × D) K}
    {C : I → Matrix (A × A) (A × A) K} {U : Matrix D A K} {V : Matrix A D K}
    (h : Fits P Q C U V) (g : Holant.Oracle.Chart.Transfer.BasisMap D D K)
    (p : P' = g.push P) (q : ∀ i, Q' i = (g.pair g.dual).push (Q i)) :
    Fits P' Q' C (g.u * U) (V * g.v) := by
  constructor
  · rw [p,Holant.Oracle.Chart.Transfer.BasisMap.push,← h.project]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc g.v,g.vu,Matrix.one_mul,h.inverse]
  · intro i
    rw [q i,h.slots i]
    change stack g.u g.v * (stack U V * C i * stack V U) * stack g.v g.u = _
    rw [← stack_mul,← stack_mul]
    simp only [Matrix.mul_assoc]

end Holant.Oracle.Chart.JointFrame

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Descent Many.Restart Pauli Pauli.Sites.Selection
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → Fintype (J x)] in
/-- For each live terminal head the geometric word inclusion is a
single product frame for every real slot; no extra frame is chosen. -/
theorem physical_mask_head_fits (w : Head) (j : Cut.Used (heads.P w)) :
    let m := model w.1
    let n := m.model
    let grid := (n.scan.Selection.item (headAt (Many.ends (G w.1)) w.2)).L
    let tag : n.scan.Selection.J (headAt (Many.ends (G w.1)) w.2) := heads.tag w j
    let _ : ∀ i, Fintype (grid.T tag i) := grid.dim tag
    let _ : ∀ i, Nonempty (grid.T tag i) := grid.live tag
    let U : Matrix D (JointFrame.Word (grid.T tag)) (Ω w.1) := (m.gauge w.2).val * inc (Ω w.1) (PartialGrid.slot (n.placement.plan.loc w.2) tag)
    let V : Matrix (JointFrame.Word (grid.T tag)) D (Ω w.1) := (inc (Ω w.1) (PartialGrid.slot (n.placement.plan.loc w.2) tag))ᵀ * (m.gauge w.2).inv
    JointFrame.Fits ((heads.P w j.val).map (θ w.1).toRingHom)
      (fun i : grid.I => (heads.guardedSlot w j.val (slotNumber (model := model) w i)).map (θ w.1).toRingHom)
      canonicalSlot U V := by
  let m := model w.1
  let n := m.model
  let _ : CharP (Ω w.1) n.p := n.characteristic
  let grid := (n.scan.Selection.item (headAt (Many.ends (G w.1)) w.2)).L
  let tag : n.scan.Selection.J (headAt (Many.ends (G w.1)) w.2) := heads.tag w j
  let _ : ∀ i, Fintype (grid.T tag i) := grid.dim tag
  let _ : ∀ i, Nonempty (grid.T tag i) := grid.live tag
  let inclusion := PartialGrid.slot (n.placement.plan.loc w.2) tag
  let C := inc ℂ inclusion
  let B := inc (Ω w.1) inclusion
  let P₀ := Controlled.conj (terminalFrame model w).source.g ((terminalHead model w).U.E tag)
  let Q₀ (i : grid.I) := Controlled.conj
    ((terminalFrame model w).source.pair (terminalFrame model w).source.dual).g (grid.matrixSector i tag)
  have small : d < n.p := by
    have large : d ^ 2 < n.p := (max_lt_iff.mp (max_lt_iff.mp n.conditions.scanBound).2).1
    have positive : 0 < d := Fintype.card_pos
    nlinarith
  have restBound (i : grid.I) : Fintype.card (Rest (grid.T tag) i) ≤ d := by
    let pick : grid.T tag i := Classical.choice inferInstance
    let intoWord : Rest (grid.T tag) i ↪ JointFrame.Word (grid.T tag) :=
      ⟨fun r => (Equiv.piSplitAt i (grid.T tag)).symm (pick,r),by
        intro a b equal
        have h := congrArg (Equiv.piSplitAt i (grid.T tag)) equal
        simpa using congrArg Prod.snd h⟩
    exact (Fintype.card_le_of_injective intoWord intoWord.injective).trans
      (Fintype.card_le_of_injective inclusion inclusion.injective)
  have unit (i : grid.I) : (Fintype.card (Rest (grid.T tag) i) : Ω w.1) ≠ 0 := by
    have bound := (restBound i).trans_lt small
    have positive : 0 < Fintype.card (Rest (grid.T tag) i) := Fintype.card_pos
    intro zero
    have div := (CharP.cast_eq_zero_iff (Ω w.1) n.p _).mp zero
    exact bound.not_ge (Nat.le_of_dvd positive div)
  have projectSource : C * Cᵀ = P₀ := by
    rw [show P₀ = Matrix.diagonal (fun x => if n.placement.plan.mask w.2 tag x then 1 else 0) from
      heads.mask_source w j]
    ext x y
    have mask (z : D) : n.placement.plan.mask w.2 tag z ↔ z ∈ Set.range inclusion :=
      ⟨fun ⟨a,h⟩ => ⟨a,h.symm⟩,fun ⟨a,h⟩ => ⟨a,h.symm⟩⟩
    dsimp only [C]
    simp only [mask]
    by_cases hit : x ∈ Set.range inclusion
    · obtain ⟨a,rfl⟩ := hit
      rw [inc_at]
      by_cases same : inclusion a = y
      · subst y
        simp [inc]
      · simp [inc,same,Ne.symm same]
    · rw [inc_out inclusion _ x hit]
      simp only [Matrix.diagonal_apply,ite_eq_right hit,ite_self]
  have sourceFits : JointFrame.Fits P₀ Q₀ canonicalSlot C Cᵀ := by
    refine ⟨projectSource,inc_left inclusion,?_⟩
    intro i
    have slot := m.playback.source_slot_mask w.2 tag i
    dsimp only at slot
    rw [inc_adjoint] at slot
    exact slot
  obtain ⟨P,hP,eP⟩ := heads.scalar w j
  have slots (i : grid.I) : ∃ Q, Along n.place (Q₀ i) Q ∧
      (heads.guardedSlot w j.val (slotNumber (model := model) w i)).map (θ w.1).toRingHom =
        ((terminalFrame model w).numeric.pair (terminalFrame model w).numeric.dual).push Q := by
    obtain ⟨Q,hQ,eQ⟩ := heads.matrix w j i
    exact ⟨Q,hQ,by erw [heads.guardedSlot_at w j.val i]; exact eQ⟩
  choose Q hQ eQ using slots
  have specialized : JointFrame.Fits P Q canonicalSlot B Bᵀ :=
    JointFrame.Fits.redecide (JointFrame.Fits.specialize (A := grid.T tag)
      (JointFrame.Fits.redecide sourceFits) hP hQ (Along.coordinate_inclusion n.place inclusion)
      (Along.coordinate_restriction n.place inclusion) unit)
  have numeric : (terminalFrame model w).numeric = BasisMap.fromUnit (m.gauge w.2) := by
    change BasisMap.fromUnit (Physical.atVertex (Many.ends (G w.1)) m.gauge
      (headAt (Many.ends (G w.1)) w.2).1 (headAt (Many.ends (G w.1)) w.2).2) = _
    unfold Physical.atVertex Physical.edge Physical.dual
    rw [show Many.ends (G w.1) (headAt (Many.ends (G w.1)) w.2) = (w.2,false) from
      (Many.ends (G w.1)).apply_symm_apply _]
    rfl
  have lifted := specialized.push (terminalFrame model w).numeric eP eQ
  rw [numeric] at lifted
  exact lifted

end Holant.Oracle.Modular.TerminalProjectors
