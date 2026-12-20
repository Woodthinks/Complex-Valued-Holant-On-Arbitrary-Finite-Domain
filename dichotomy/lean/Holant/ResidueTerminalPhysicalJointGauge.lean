import Holant.ResidueTerminalPhysicalHeadFits
import Holant.MachineTerminalShapeSlotGauge
import Holant.ResidueTerminalShapeAgreement
import Holant.MachineTerminalPaddedFits
import Holant.MachineTerminalJointPadding
import Holant.MachineTerminalJointGaugeAction

/-! The searched and physical frames at an actual terminal head have
one shared product gauge, including padded slots. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {I D A K L : Type} [Fintype I] [Fintype D] [Fintype A] [DecidableEq A] [Field K] [Field L]
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {C : I → Matrix (A × A) (A × A) K} {U : Matrix D A K} {V : Matrix A D K}

omit [Fintype I] in
theorem Fits.map_field (h : Fits P Q C U V) (φ : K →+* L) :
    Fits (P.map φ) (fun i => (Q i).map φ) (fun i => (C i).map φ) (U.map φ) (V.map φ) := by
  refine ⟨?_,?_,?_⟩
  · rw [← Matrix.map_mul,h.project]
  · rw [← Matrix.map_mul,h.inverse,Matrix.map_one] <;> simp
  · intro i
    rw [h.slots,Matrix.map_mul,Matrix.map_mul]
    have aux {Y Z : Type} (A : Matrix Y Z K) (B : Matrix Z Y K) :
        (stack A B).map φ = stack (A.map φ) (B.map φ) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [stack,Matrix.map_apply]
    rw [aux,aux]

theorem Fits.cast_shape {d : ℕ} [DecidableEq I] {s t : Shape I d}
    {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}
    (e : s = t) (h : Fits P Q (shapeSlot s) U V) :
    let b : ShapeWord s ≃ ShapeWord t := Equiv.cast (congrArg ShapeWord e)
    Fits P Q (shapeSlot t) (U.submatrix id b.symm) (V.submatrix b.symm id) := by
  subst t
  exact h

end Holant.Oracle.Chart.JointFrame

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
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
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

omit [(x : X) → Fintype (J x)] in
/-- The sector coefficient change and every real slot conjugation are
obtained simultaneously from the very same searched frame. -/
theorem physical_searched_joint_gauge (w : Head) (j : Cut.Used (heads.P w))
    (large : d ^ 2 < p w.1) :
    let m := model w.1
    let tag := heads.tag w j
    let s := heads.geometricShape w j
    let state : Book.Active (fun w => heads.P w j.val) := ⟨w,j.property⟩
    let sh : joint.selectedShape w j.val j.property = s := heads.selectedShape_eq_geometric joint w j large
    let shWord : ShapeWord (joint.selectedShape w j.val j.property) ≃ ShapeWord s :=
      Equiv.cast (congrArg ShapeWord sh)
    let digits := paddedWordEquiv (heads.numberedSlots w) (heads.geometricSlot_le w j)
    let U₀ : Matrix D (ShapeWord s) (Ω w.1) := ((m.gauge w.2).val * inc (Ω w.1) (PartialGrid.slot (m.model.placement.plan.loc w.2) tag)).submatrix id digits.symm
    let V₀ : Matrix (ShapeWord s) D (Ω w.1) := ((inc (Ω w.1) (PartialGrid.slot (m.model.placement.plan.loc w.2) tag))ᵀ * (m.gauge w.2).inv).submatrix digits.symm id
    let U₁ := (((joint.books j.val).U state).map (θ w.1).toRingHom).submatrix id shWord.symm
    let V₁ := (((joint.books j.val).V state).map (θ w.1).toRingHom).submatrix shWord.symm id
    ∃ (c : Ω w.1) (X Z : ∀ i : Fin d,Matrix (ShapeLetter s i) (ShapeLetter s i) (Ω w.1)),
      c ≠ 0 ∧ (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
      V₁ * U₀ = c • kron X ∧ V₀ * U₁ = c⁻¹ • kron Z ∧
      (∀ f : ShapeWord s → Ω w.1,V₁ *ᵥ (U₀ *ᵥ f) = c • (kron X *ᵥ f)) ∧
      (∀ i (M : Matrix (ShapeLetter s i) (ShapeLetter s i) (Ω w.1)),
        V₁ * (U₀ * slotMatrix (A := ShapeLetter s) i M * V₀) * U₁ = slotMatrix (A := ShapeLetter s) i (X i * M * Z i)) ∧
      (∀ i,0 < (s i).val →
        (stack U₁ V₁ * slotEmbedding (A := ShapeLetter s) (K := Ω w.1) i = (stack U₀ V₀ * slotEmbedding (A := ShapeLetter s) (K := Ω w.1) i) * stack (Z i) (X i) ∧
         slotReadback (A := ShapeLetter s) (K := Ω w.1) i * stack V₁ U₁ = stack (X i) (Z i) * (slotReadback (A := ShapeLetter s) (K := Ω w.1) i * stack V₀ U₀))) ∧
      JointFrame.Fits ((heads.P w j.val).map (θ w.1).toRingHom)
        (fun i => (heads.guardedSlot w j.val i).map (θ w.1).toRingHom) (shapeSlot s) U₀ V₀ ∧
      JointFrame.Fits ((heads.P w j.val).map (θ w.1).toRingHom)
        (fun i => (heads.guardedSlot w j.val i).map (θ w.1).toRingHom) (shapeSlot s) U₁ V₁ := by
  let m := model w.1
  let grid := (terminalHead model w).U.L
  let tag := heads.tag w j
  let s := heads.geometricShape w j
  let state : Book.Active (fun w => heads.P w j.val) := ⟨w,j.property⟩
  let sh : joint.selectedShape w j.val j.property = s := heads.selectedShape_eq_geometric joint w j large
  let shWord : ShapeWord (joint.selectedShape w j.val j.property) ≃ ShapeWord s :=
    Equiv.cast (congrArg ShapeWord sh)
  let digits := paddedWordEquiv (heads.numberedSlots w) (heads.geometricSlot_le w j)
  let U₀ : Matrix D (ShapeWord s) (Ω w.1) := ((m.gauge w.2).val * inc (Ω w.1) (PartialGrid.slot (m.model.placement.plan.loc w.2) tag)).submatrix id digits.symm
  let V₀ : Matrix (ShapeWord s) D (Ω w.1) := ((inc (Ω w.1) (PartialGrid.slot (m.model.placement.plan.loc w.2) tag))ᵀ * (m.gauge w.2).inv).submatrix digits.symm id
  let U₁ := (((joint.books j.val).U state).map (θ w.1).toRingHom).submatrix id shWord.symm
  let V₁ := (((joint.books j.val).V state).map (θ w.1).toRingHom).submatrix shWord.symm id
  let P := (heads.P w j.val).map (θ w.1).toRingHom
  let Q (i : Fin d) := (heads.guardedSlot w j.val i).map (θ w.1).toRingHom
  have allQ : numberedProjector (heads.numberedSlots w)
      (fun i => Q (slotNumber (model := model) w i)) = Q := by
    funext i
    by_cases h : ∃ k : grid.I,slotNumber (model := model) w k = i
    · obtain ⟨k,rfl⟩ := h
      exact numberedProjector_at _ _ k
    · have absent : ∀ k : grid.I,slotNumber (model := model) w k ≠ i := by simpa using h
      rw [numberedProjector_absent _ _ i absent]
      unfold Q
      rw [heads.guardedSlot_absent w j.val i absent]
      ext
      simp
  have physical : JointFrame.Fits P Q (shapeSlot s) U₀ V₀ := by
    let _ : ∀ i, Fintype (grid.T tag i) := grid.dim tag
    let _ : ∀ i, Nonempty (grid.T tag i) := grid.live tag
    have fit := JointFrame.Fits.padded (A := grid.T tag) (heads.numberedSlots w)
      (heads.geometricSlot_le w j) (JointFrame.Fits.redecide (heads.physical_mask_head_fits w j))
    erw [allQ] at fit
    exact fit
  have searched : JointFrame.Fits P Q (shapeSlot s) U₁ V₁ := by
    have fit := ((joint.books j.val).fit state).map_field (θ w.1).toRingHom
    have slots : (fun i => (shapeSlot (joint.selectedShape w j.val j.property) i).map (θ w.1).toRingHom) =
        shapeSlot (joint.selectedShape w j.val j.property) := by
      funext i
      exact shape_map (θ w.1).toRingHom _ i
    erw [slots] at fit
    exact JointFrame.Fits.cast_shape sh fit
  have bound : d < p w.1 := by have pos : 0 < d := Fintype.card_pos; nlinarith
  have units (i : Fin d) : (Fintype.card (Rest (ShapeLetter s) i) : Ω w.1) ≠ 0 :=
    shape_unit (Ω w.1) bound s i
  let _ : ∀ i,Nonempty (ShapeLetter s i) := fun i => ⟨⟨0,by simp⟩⟩
  obtain ⟨c,X,Z,hc,xz₀,zx₀,forward,back⟩ :=
    JointFrame.Fits.product_change (A := ShapeLetter s)
      (JointFrame.Fits.redecide physical.complete) (JointFrame.Fits.redecide searched.complete)
      (canonical_locus units)
  have xz (i : Fin d) : X i * Z i = 1 := recode_inverse (xz₀ i)
  have zx (i : Fin d) : Z i * X i = 1 := recode_inverse (zx₀ i)
  have slotEq (i : Fin d) (M : Matrix (ShapeLetter s i) (ShapeLetter s i) (Ω w.1)) :
      V₁ * (U₀ * slotMatrix (A := ShapeLetter s) i M * V₀) * U₁ = slotMatrix (A := ShapeLetter s) i (X i * M * Z i) := by
    rw [show V₁ * (U₀ * slotMatrix (A := ShapeLetter s) i M * V₀) * U₁ =
        (V₁ * U₀) * slotMatrix (A := ShapeLetter s) i M * (V₀ * U₁) by simp only [Matrix.mul_assoc],
      forward,back,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      inv_mul_cancel₀ hc,one_smul,kron_slot_conjugate X Z xz₀]
  refine ⟨c,X,Z,hc,xz,zx,forward,back,?_,slotEq,?_,physical,searched⟩
  · intro f
    rw [Matrix.mulVec_mulVec,forward,Matrix.smul_mulVec]
  · intro i positive
    have h := physical.routeShapeSlot_change searched units X Z xz zx slotEq i positive
    simpa only [JointFrame.Fits.routeShapeSlot] using h
end Holant.Oracle.Modular.TerminalProjectors
