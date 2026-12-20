import Holant.MachineFibreSelectedSlot
import Holant.MachineFibreNumberedLift

/-! Identification of the selected and compact alphabets preserves their integer digits. -/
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



private theorem letterTransport_val {I : Type} {k : ℕ} {s t : Shape I k} {i j : I}
    (hs : s = t) (hi : i = j) (u : ShapeLetter s i) :
    (letterTransport hs hi u).val = u.val := by
  subst t
  subst j
  rfl

omit [∀ x,Fintype (J x)] in
theorem selectedRouteEnd_numbered (y : Y)
    (j : Fin d) (hit : sector y = j) (nz : heads.P (head y) j ≠ 0)
    (pos : 0 < (heads.nativeShape joint (root y) (finish y) j nz
      ((S (root y)).formalSlot (finish y))).val)
    {p : ℕ} [CharP (J (root y)) p] (large : d < p) :
    ∃ a : heads.nativeLetters joint (root y) (finish y) j nz ≃ ShapeLetter s slot,
      (∀ u,(a u).val = u.val) ∧
      SlotLift.Numbered (θ (root y)).toRingHom idx
        (heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y)
        (heads.extendedSlot joint (root y) (finish y) j nz pos large) a := by
  subst j
  exact ⟨letterTransport (shape y) (same y),letterTransport_val (shape y) (same y),
    heads.selectedRouteEnd_extended joint root finish sector live s shape slot same positive unit y pos large⟩

end Holant.Oracle.Modular.TerminalProjectors
