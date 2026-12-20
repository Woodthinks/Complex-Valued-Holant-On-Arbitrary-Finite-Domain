import Holant.ClassicalRoutePhysicalMenu
import Holant.ResidueTerminalSelectedRouteEnd
import Holant.MachineTerminalSlotMap
import Holant.MachineTerminalSlotWordEquiv

/-! The selected route end, after mapping to the common overfield, is
the selected joint frame's embedding/readback in the actual orientation. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Transfer Oracle.Tour Oracle.Book
  Many.Restart Pauli Pauli.Sites.Scan
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  {Y : Type} (root : Y → X) (finish : ∀ y,End (((terminalData T G ρ e i₀ z) (root y)).formalSize (Fintype.card D)))
  (sector : Y → Fin (Fintype.card D)) (live : ∀ y,heads.P ⟨root y,((terminalData T G ρ e i₀ z) (root y)).formalWire (finish y)⟩ (sector y) ≠ 0)
  (s : Shape (Fin (Fintype.card D)) (Fintype.card D))
  (shape : ∀ y,(joint.books (sector y)).shape
      ⟨⟨root y,((terminalData T G ρ e i₀ z) (root y)).formalWire (finish y)⟩,live y⟩ = s)
  (slot : Fin (Fintype.card D)) (same : ∀ y,((terminalData T G ρ e i₀ z) (root y)).formalSlot (finish y) = slot)
  (positive : 0 < (s slot).val)
  (unit : ∀ y,(Fintype.card (Rest (ShapeLetter s) slot) : J (root y)) ≠ 0)

local notation "head" => (fun y : Y => (⟨root y,(S (root y)).formalWire (finish y)⟩ : Data.HeadRequest S))

omit [(x : X) → Fintype (J x)] in
theorem selectedRouteEnd_map (y : Y) :
    let U := (joint.selectedFrameU head sector live s shape y).map (θ (root y)).toRingHom
    let V := (joint.selectedFrameV head sector live s shape y).map (θ (root y)).toRingHom
    let A := stack U V * slotEmbedding slot
    let B := slotReadback slot * stack V U
    let endSlot := heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y
    (endSlot.U.map (θ (root y)).toRingHom =
      (if (finish y).2 then Bᵀ else A).submatrix idx id) ∧
    (endSlot.V.map (θ (root y)).toRingHom =
      (if (finish y).2 then Aᵀ else B).submatrix id idx) := by
  let native := joint.selectedRouteSlot head sector live s shape slot positive unit y
  have orient (side : Bool) : (native.oriented side).U =
      (if side then native.Vᵀ else native.U) ∧
      (native.oriented side).V = (if side then native.Uᵀ else native.V) := by
    cases side <;> exact ⟨rfl,rfl⟩
  let φ := (θ (root y)).toRingHom
  have action (side : Bool) :
      (((native.oriented side).U.submatrix idx id).map φ =
        (if side then (native.V.map φ)ᵀ else native.U.map φ).submatrix idx id) ∧
      (((native.oriented side).V.submatrix id idx).map φ =
        (if side then (native.U.map φ)ᵀ else native.V.map φ).submatrix id idx) := by
    rw [(orient side).1,(orient side).2]
    cases side <;> exact ⟨rfl,rfl⟩
  have result := action (finish y).2
  simp only [native,Aligned.selectedRouteSlot,JointFrame.routeShapeSlot_map_U,
    JointFrame.routeShapeSlot_map_V] at result
  exact result

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (number : I ↪ Fin (Fintype.card D)) (letter : ∀ i,A i ≃ ShapeLetter s (number i))
  (word : JointFrame.Word A ≃ ShapeWord s)
  (coordinates : ∀ z i,word z (number i) = letter i (z i))
  (padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (ShapeLetter s j))
  (localU : ∀ y,Matrix D (JointFrame.Word A) (Ω (root y)))
  (localV : ∀ y,Matrix (JointFrame.Word A) D (Ω (root y)))
  (frameU : ∀ y,(joint.selectedFrameU (fun y : Y => (⟨root y,((terminalData T G ρ e i₀ z) (root y)).formalWire (finish y)⟩ : Data.HeadRequest (terminalData T G ρ e i₀ z))) sector live s shape y).map (θ (root y)).toRingHom =
    (localU y).submatrix id word.symm)
  (frameV : ∀ y,(joint.selectedFrameV (fun y : Y => (⟨root y,((terminalData T G ρ e i₀ z) (root y)).formalWire (finish y)⟩ : Data.HeadRequest (terminalData T G ρ e i₀ z))) sector live s shape y).map (θ (root y)).toRingHom =
    (localV y).submatrix word.symm id)

include coordinates padding frameU frameV in
omit [(x : X) → Fintype (J x)] [∀ (i : I), Nonempty (A i)] in
/-- Read the actual selected route end in physical local slot letters;
the side bit determines the reciprocal transpose orientation. -/
theorem selectedRouteEnd_local (i : I) (slotEq : number i = slot) (y : Y) :
    let u := (letter i).trans (Equiv.cast (congrArg (ShapeLetter s) slotEq))
    let f := u.prodCongr u
    let A₀ := stack (localU y) (localV y) * slotEmbedding (A := A) i
    let B₀ := slotReadback (A := A) i * stack (localV y) (localU y)
    let endSlot := heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y
    (endSlot.U.map (θ (root y)).toRingHom =
      (if (finish y).2 then B₀ᵀ else A₀).submatrix idx f.symm) ∧
    (endSlot.V.map (θ (root y)).toRingHom =
      (if (finish y).2 then A₀ᵀ else B₀).submatrix f.symm idx) := by
  subst slot
  let _ : ∀ r,Nonempty (ShapeLetter s r) := fun _ => ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  let f := (letter i).prodCongr (letter i)
  have h := slotWord_lift number letter word coordinates padding (localU y) (localV y) i
  have hu := h.1
  have hv := h.2
  have cancel : Prod.map (letter i) (letter i) ∘ Prod.map (letter i).symm (letter i).symm = id := by
    funext x
    rcases x with ⟨x,y⟩
    simp
  have original := heads.selectedRouteEnd_map joint root finish sector live s shape (number i)
    same positive unit y
  dsimp only at original ⊢
  rw [frameU y,frameV y] at original
  cases side : (finish y).2
  · simp only [side,Bool.false_eq_true,ite_false] at original ⊢
    constructor
    · rw [original.1]
      have lifted := congrArg (fun R => R.submatrix idx f.symm) hu
      simpa [f,Matrix.submatrix_submatrix,cancel] using lifted
    · rw [original.2]
      have lifted := congrArg (fun R => R.submatrix f.symm idx) hv
      simpa [f,Matrix.submatrix_submatrix,cancel] using lifted
  · simp only [side,ite_true] at original ⊢
    constructor
    · rw [original.1]
      have lifted := congrArg (fun R => Rᵀ.submatrix idx f.symm) hv
      simpa [f,Matrix.transpose_submatrix,Matrix.submatrix_submatrix,cancel] using lifted
    · rw [original.2]
      have lifted := congrArg (fun R => Rᵀ.submatrix f.symm idx) hu
      simpa [f,Matrix.transpose_submatrix,Matrix.submatrix_submatrix,cancel] using lifted

end Holant.Oracle.Modular.TerminalProjectors
