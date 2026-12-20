import Holant.ResidueTerminalRouteGuard
import Holant.MachineRouteProjectorTrace
import Holant.ClassicalRouteSpinComparison

/-! The target projector used to normalize an actual reset visit has
nonzero trace in its joint comparison frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

omit [(x : X) → Fintype (J x)] in
theorem guardedSlot_trace_nonzero (w : Data.HeadRequest S) (j : Cut.Used (heads.P w))
    (i : (terminalHead model w).U.L.I) :
    (heads.guardedSlot w j.val (slotNumber (model := model) w i)).trace ≠ 0 := by
  rw [heads.guardedSlot_at]
  let m := (model w.1).model
  let _ : CharP (Ω w.1) m.p := m.characteristic
  have large : d ^ 2 < m.p := (max_lt_iff.mp (max_lt_iff.mp m.conditions.scanBound).2).1
  exact HoldsMatrixSector.trace_nonzero (terminalHead model w).U.L i (heads.tag w j) (heads.matrix w j i) large

omit [(x : X) → Fintype (J x)] in
theorem routeProjector_trace_nonzero (x : X) (s : End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩))
    (index : Fin (Fintype.card (D × D)) ≃ D × D)
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (slot : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s) :
    (Data.routeProjector heads.routeTable index x s j.val).trace ≠ 0 := by
  have nz := heads.guardedSlot_trace_nonzero ⟨x,(S x).formalWire s⟩ j i
  rw [slot] at nz
  let R := heads.routeTable x ((S x).formalWire s) j.val ((S x).formalSlot s)
  have trace_oriented : (oriented s.2 R).trace ≠ 0 := by
    cases side : s.2 with
    | false => simpa [oriented,side,R,routeTable] using nz
    | true => simpa [oriented,side,R,routeTable,Matrix.trace_transpose] using nz
  have trace_index : ((oriented s.2 R).submatrix index index).trace = (oriented s.2 R).trace := by
    exact index.sum_comp (fun a => oriented s.2 R a a)
  change ((oriented s.2 R).submatrix index index).trace ≠ 0
  rw [trace_index]
  exact trace_oriented

omit [(x : X) → Fintype (J x)] in
theorem routeProjector_frame_trace_nonzero (x : X) (s : End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩))
    (index : Fin (Fintype.card (D × D)) ≃ D × D)
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (slot : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s)
    (frame : Pauli.Route.SpinFrame D (Ω x)) :
    let V := Pauli.Route.numberedGauge index frame.2
    (V.U * (Data.routeProjector heads.routeTable index x s j.val).map (θ x).toRingHom * V.V).trace ≠ 0 := by
  dsimp only
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,(Pauli.Route.numberedGauge index frame.2).vu,Matrix.one_mul,
    trace_map_exchange]
  exact (map_ne_zero (θ x).toRingHom).mpr (heads.routeProjector_trace_nonzero x s j index i slot)

omit [(x : X) → Fintype (J x)] in
theorem routeProjector_along_head (x : X) (s : End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩))
    (index : Fin (Fintype.card (D × D)) ≃ D × D)
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (slot : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s)
    (side : s.2 = false) :
    let frame := (terminalFrame model ⟨x,(S x).formalWire s⟩).routeSpin
    let c := Pauli.Route.numberedGauge index frame.1
    let f := Pauli.Route.numberedGauge index frame.2
    Along (model x).model.place
      (c.U * (((terminalHead model ⟨x,(S x).formalWire s⟩).U.L.matrixSector i
        (heads.tag ⟨x,(S x).formalWire s⟩ j)).submatrix index index) * c.V)
      (f.U * (Data.routeProjector heads.routeTable index x s j.val).map (θ x).toRingHom * f.V) := by
  have h := (heads.supportedSlot_holds ⟨x,(S x).formalWire s⟩ i j).to_numbered_along index
  rw [heads.supportedSlot_used] at h
  have eq : Data.routeProjector heads.routeTable index x s j.val =
      (heads.R ⟨x,(S x).formalWire s⟩ j.val (slotNumber (model := model)
        ⟨x,(S x).formalWire s⟩ i)).submatrix index index := by
    unfold Data.routeProjector Data.formalSlotProjector routeTable
    rw [side,oriented_false,← slot,heads.guardedSlot_at]
  rwa [eq]

omit [(x : X) → Fintype (J x)] in
theorem routeProjector_along_tail (x : X) (s : End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩))
    (index : Fin (Fintype.card (D × D)) ≃ D × D)
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (slot : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s)
    (side : s.2 = true) :
    let frame := (terminalFrame model ⟨x,(S x).formalWire s⟩).dual.routeSpin
    let c := Pauli.Route.numberedGauge index frame.1
    let f := Pauli.Route.numberedGauge index frame.2
    Along (model x).model.place
      (c.U * ((((terminalHead model ⟨x,(S x).formalWire s⟩).U.L.matrixSector i
        (heads.tag ⟨x,(S x).formalWire s⟩ j))ᵀ).submatrix index index) * c.V)
      (f.U * (Data.routeProjector heads.routeTable index x s j.val).map (θ x).toRingHom * f.V) := by
  have h := (heads.supportedSlot_holds_opposite ⟨x,(S x).formalWire s⟩ i j).to_numbered_along index
  rw [heads.supportedSlot_used] at h
  have eq : Data.routeProjector heads.routeTable index x s j.val =
      ((heads.R ⟨x,(S x).formalWire s⟩ j.val (slotNumber (model := model)
        ⟨x,(S x).formalWire s⟩ i))ᵀ).submatrix index index := by
    unfold Data.routeProjector Data.formalSlotProjector routeTable
    rw [side,oriented_true,← slot,heads.guardedSlot_at]
  rwa [eq]

end Holant.Oracle.Modular.TerminalProjectors
