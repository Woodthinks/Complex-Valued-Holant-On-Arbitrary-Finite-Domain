import Holant.MachineFibreAxisPair

/-! The square coefficient of a visit and its rectangular wire form represent the same padded matrix. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)



open Oracle.Tour Oracle.Transfer Oracle.Transfer.RegisteredCycle Oracle.Chart.Transfer
  ClassicalSum.Cycle ClassicalSum.Cycle.Transition Channel.Filtration.Link

variable {k : Type} [Field k] (ν : Descent.Place k) {n : ℕ}
  (frame : ∀ e,AxisFrame D (B.axisCarrier x e) k)
  (project : End n → Matrix (D × D) (D × D) k)
  (entry : End n → End n → MapOn (D × D) k)

local notation "wire" => (fun z : AxisEnds (W:=W) (Ω:=Ω) => (B.axisPin edge z).1)
local notation "spin" => (B.axisSpin x)
local notation "port" => (fun (q : CoverRetainedPair x T) (b : Bool) =>
  (⟨q.1,(retainedPairPort x T q b).val⟩ : AxisEnds (W:=W)))
local notation "source₀" => (fun (q : CoverRetainedPair x T) (b : Bool) =>
  padPair (B.rowSpin edge x h q.1 (retainedPairPort x T q b).val)
    (B.rowSpin edge x h q.1 (retainedPairPort x T q (!b)).val)
    (directedRetainedPair x T q b))

theorem padPair_move {X Y A₀ B₀ Z : Type} (l : A₀ ↪ Z) (r : B₀ ↪ Z) (f : X ≃ A₀) (g : Y ≃ B₀)
    (M : Matrix X Y k) :
    padPair l r (M.submatrix f.symm g.symm) =
      padPair (f.toEmbedding.trans l) (g.toEmbedding.trans r) M := by
  have h := (padPair_retype l r f g (M.submatrix f.symm g.symm)).symm
  have eq : (M.submatrix f.symm g.symm).submatrix f g = M := by
    ext a b
    exact congrArg₂ M (f.symm_apply_apply a) (g.symm_apply_apply b)
  rw [eq] at h
  exact h

set_option maxHeartbeats 15000 in
def PairReading (u : Ω × V) (a b : W.Positions u.2) {Y : Type}
    (l : Y ≃ W.Row u.2 (x u.1 u.2).val a) (r : Y ≃ W.Row u.2 (x u.1 u.2).val b)
    (M : Matrix Y Y k) : Prop :=
  a ∈ retained x u → b ∈ retained x u →
    FramedReading ν (W.ketAt f u.2 (x u.1 u.2).val)
      (fun i => (rowFrame F u.2 (x u.1 u.2).val i).val) a b l r M

end Holant.Pauli.Sites.Selection.Plan.Viewed
