import Holant.ClassicalRoutePhysicalMenu
import Holant.ResidueTerminalSelectedRouteEnd
import Holant.MachineRouteSlotSupport
import Holant.ClassicalRouteFaithful

/-! The numerical anchor at a present selected head slot is a valid
route step with its own support. -/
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
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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

open Oracle.Transfer Oracle.Tour Oracle.Book

open Oracle.Transfer Oracle.Tour ClassicalSum.Cycle.Transition

variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (x : X) (s : End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)))
  (j : Fin (Fintype.card D)) (sector : heads.P ⟨x,((terminalData T G ρ e i₀ z) x).formalWire s⟩ j ≠ 0)

local notation "P" => (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D) x s j)

include joint large sector

omit [(x : X) → Fintype (J x)] in
theorem routeProjector_support (nonzero : P ≠ 0) : Support P := by
  let w : Data.HeadRequest S := ⟨x,(S x).formalWire s⟩
  let state : Oracle.Chart.JointFrame.Book.Active (fun w => heads.P w j) := ⟨w,sector⟩
  let shape := (joint.books j).shape state
  let slot := (S x).formalSlot s
  have nonzeroSlot : heads.guardedSlot w j slot ≠ 0 := by
    intro zero
    apply nonzero
    simp [Data.routeProjector,Data.formalSlotProjector,routeTable,w,slot,zero,Oracle.Chart.oriented]
  have positive : 0 < (shape slot).val :=
    ((joint.books j).fit state).shape_positive_of_slot_nonzero slot nonzeroSlot
  have small : d < p x := by
    have pos : 0 < d := Fintype.card_pos
    nlinarith [large x]
  let unit : ∀ _ : Unit,(Fintype.card (Oracle.Chart.JointFrame.Rest (JointFrame.ShapeLetter shape) slot) : J x) ≠ 0 :=
    fun _ => JointFrame.shape_unit (J x) small shape slot
  let lift := heads.selectedRouteEnd joint (fun _ : Unit => x) (fun _ => s) (fun _ => j)
    (fun _ => sector) shape (fun _ => rfl) slot (fun _ => rfl) positive unit ()
  have bounded : Fintype.card (JointFrame.ShapeLetter shape slot) ≤ d := by
    have pos : 0 < d := Fintype.card_pos
    have h := (shape slot).isLt
    simp only [JointFrame.ShapeLetter,Fintype.card_fin]
    omega
  let _ : Nonempty (JointFrame.ShapeLetter shape slot) := ⟨⟨0,by simp⟩⟩
  exact lift.support_of_large (by nlinarith [large x])

omit [(x : X) → Fintype (J x)] in
theorem routeAnchor_step (key : Key d (Fintype.card (D × D)) (J x))
    (present : Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x s j = some key) :
    key.1 = j ∧ key.2.1 = j ∧ Pauli.Route.StepAt P P key.2.2 := by
  have nonzero : P ≠ 0 := by
    intro zero
    simp [Data.routeAnchor,zero] at present
  have support := heads.routeProjector_support joint large x s j sector nonzero
  have eq : key = (j,j,Y P) := by
    simpa [Data.routeAnchor,nonzero] using present.symm
  subst key
  refine ⟨rfl,rfl,P,True,⟨support,support,?_,?_⟩⟩
  · intro _
    exact ⟨P,⟨support.square,support.square,support.square,support.square⟩,rfl⟩
  · intro no
    exact (no trivial).elim

end Holant.Oracle.Modular.TerminalProjectors
