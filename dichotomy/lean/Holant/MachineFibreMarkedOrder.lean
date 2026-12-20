import Holant.MachineFibreMarkedAddress
import Holant.MachineFibreRelayOrder
import Holant.MachineRelayTables

/-! Propagated packets can be numbered directly in the working field. The enumeration at a head is independent of the visit that accesses it. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
local notation "Head" => Data.HeadRequest S
local notation "source₀" => (Data.wireIndex S).inspect enc

open Oracle.Propagation
local notation "origin" => (fun w : heads.MarkedHead => w.val.1.1)
local notation "index₀" => (Data.terminalPointIndex («S» := S) (a := d) (b := d))
local notation "point₀" => (Data.TerminalPoint S d d)
local notation "label₀" => (fun x => Relay.Label D (J x))

local notation "holds₀" => (fun w : heads.MarkedHead =>
  heads.pointHolds w.val.1 w.val.2.1 (heads.markedSector w))

theorem markedPanel_of_search
    {seed : ∀ x,point₀ x → Prop} {step : ∀ x,point₀ x → point₀ x → Prop}
    {initial : ∀ x,point₀ x × label₀ x → Prop}
    {edge : ∀ x,point₀ x × label₀ x → point₀ x × label₀ x → Prop}
    {good : ∀ x,point₀ x → label₀ x → Prop}
    (data : Data.InputData enc S) (search : Search enc index₀ l initial edge)
    (lift : ∀ x,Lift (seed x) (step x) (initial x) (edge x) (good x))
    (reach : ∀ w : heads.MarkedHead,Oracle.Propagation.closure (seed (origin w))
      (step (origin w)) (heads.markedAddress w))
    (P : ∀ w : heads.MarkedHead,Fin (heads.markedWidth w) → label₀ (origin w))
    (inj : ∀ w,Function.Injective (P w))
    (range : ∀ w M,good (origin w) (heads.markedAddress w) M ↔ M ∈ Set.range (P w))
    (correct : ∀ w i,holds₀ w i (P w i)) :
    Nonempty heads.MarkedPointPanel := by
  obtain ⟨order,read⟩ := (search.read origin heads.markedCode_origin).numbered
    (fun w => lift (origin w)) (heads.markedAddress_read data) P inj
    (fun w M => (and_iff_right (reach w)).trans (range w M))
  let perm (x : X) (c : (S x).C) (t j : Fin d) : Equiv.Perm (Fin (heads.pointCount x c t j)) :=
    if h : heads.PointMarked ⟨x,c⟩ t j then order ⟨(⟨x,c⟩,t,j),h⟩ else Equiv.refl _
  let line (w : heads.MarkedHead) (i : Fin (heads.markedWidth w)) := P w (order w i)
  refine ⟨⟨perm,fun q t j h i => line ⟨(q,t,j.val),h⟩ i,?_,?_⟩⟩
  · intro q t j h i
    rcases q with ⟨x,c⟩
    dsimp only [perm]
    rw [dite_eq_left h]
    exact correct ⟨(⟨x,c⟩,t,j.val),h⟩ _
  · intro Y code r t j h i hr hj hi
    let ask : Y → heads.MarkedHead := fun y => ⟨(r y,t,(j y).val),h y⟩
    have query : Computes code (fun y => heads.markedCode (ask y)) :=
      hr.field ((Builds.const code (Encoding.unary t.val)).field (hj.number Fin.val))
    exact read ask i query hi

end Holant.Oracle.Modular.TerminalProjectors
