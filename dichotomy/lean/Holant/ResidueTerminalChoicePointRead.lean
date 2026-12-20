import Holant.ResidueTerminalPhysicalBond
import Holant.MachineTerminalPointIndex

/-! A physical choice supplies the sector number of each formal point
from the actual wire book, including the two ends of every loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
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
theorem choice_point_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (choice : ∀ x,(S x).C → Fin d)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (r : Y → X) (s : ∀ y,Data.FormalEnd (S (r y)) d)
    (hr : Computes source (fun y => enc (r y))) (hs : Tape source (fun _ => endCode) s) :
    ((Data.terminalPointIndex («S» := S) (a := d) (b := d)).pull r).Item false (fun _ => True) source
      (fun y => heads.choicePoint (r y) (choice (r y)) (s y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,Fintype.card_pos⟩⟩
  have wire : Read source (fun y => (S (r y)).wires) (fun y => (S (r y)).formalWire (s y)) :=
    Book.at_slot (data.wires.read r hr) (fun y => (finProdFinEquiv.symm (s y).1).1)
      (hs.fst.finite.div (.const _ d))
  have name := Book.lookup (data.wires.read r hr) (choiceRead.read r hr) wire
  have sector : Tape source (fun _ => Tape.number) (fun y => choice (r y) ((S (r y)).formalWire (s y))) :=
    (Book.known name).number Fin.val
  have point : Read source (fun y => Data.terminalPointBook («S» := S) (a := d) (b := d) (r y))
      (fun y => heads.choicePoint (r y) (choice (r y)) (s y)) := hs.of_pair sector
  exact (Book.item (data.list_terminal_points.read r hr)).mpr point

end Holant.Oracle.Modular.TerminalProjectors
