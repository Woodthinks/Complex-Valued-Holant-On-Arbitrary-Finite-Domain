import Holant.MachineFibreSlotNumbering
import Holant.MachineFibreNativeSlot

/-! The branch-specific read and the fixed-sector chart use identical
coordinates after unnumbering the outside alphabet. -/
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
theorem selectedRouteEnd_extended (y : Y)
    (pos : 0 < (heads.nativeShape joint (root y) (finish y) (sector y) (live y)
      ((S (root y)).formalSlot (finish y))).val)
    {p : ℕ} [CharP (J (root y)) p] (large : d < p) :
    let u := letterTransport (shape y) (same y)
    let f := u.prodCongr u
    let sel := heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y
    let ext := heads.extendedSlot joint (root y) (finish y) (sector y) (live y) pos large
    sel.U.map (θ (root y)).toRingHom = ext.U.submatrix idx f.symm ∧
      sel.V.map (θ (root y)).toRingHom = ext.V.submatrix f.symm idx :=
  ((joint.books (sector y)).fit ⟨head y,live y⟩).routeShapeSlot_numbering (shape y) (same y)
    (joint.selectedFrame_fit head sector live s shape y) pos positive
    (shape_unit (J (root y)) large _ _) (unit y)
    (θ (root y)).toRingHom (finish y).2 idx

end Holant.Oracle.Modular.TerminalProjectors
