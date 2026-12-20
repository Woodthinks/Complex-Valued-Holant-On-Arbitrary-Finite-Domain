import Holant.ResidueTerminalSelectedEndMap

/-! The searched route end depends on the selected query, independently of its enumeration. -/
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

omit [(x : X) → Fintype (J x)] in
theorem selectedRouteEnd_point (y : Y) :
    heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y =
      heads.selectedRouteEnd joint (fun _ : Unit => root y) (fun _ => finish y)
        (fun _ => sector y) (fun _ => live y) s (fun _ => shape y) slot
        (fun _ => same y) positive (fun _ => unit y) () := rfl

omit [(x : X) → Fintype (J x)] in
theorem selectedRouteEnd_point_read (y : Y)
    {U : Matrix (Fin (Fintype.card (D × D))) (ShapeLetter s slot × ShapeLetter s slot) (Ω (root y))}
    {V : Matrix (ShapeLetter s slot × ShapeLetter s slot) (Fin (Fintype.card (D × D))) (Ω (root y))}
    (h :
      let a := heads.selectedRouteEnd joint (fun _ : Unit => root y) (fun _ => finish y)
        (fun _ => sector y) (fun _ => live y) s (fun _ => shape y) slot
        (fun _ => same y) positive (fun _ => unit y) ()
      a.U.map (θ (root y)).toRingHom = U ∧ a.V.map (θ (root y)).toRingHom = V) :
    let a := heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y
    a.U.map (θ (root y)).toRingHom = U ∧ a.V.map (θ (root y)).toRingHom = V := by
  rw [heads.selectedRouteEnd_point]
  exact h

end Holant.Oracle.Modular.TerminalProjectors
