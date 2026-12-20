import Holant.ScalarCoverFibreTypedRows

/-! Read the solver's compatible cover directly in the common axis
coordinates of its physical contribution. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

variable {K : Type} {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) K)
  (reg : ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → K)
  (M : ∀ p : CoverPair x T, ResiduePair (K:=K) x T p)

private theorem split_axis_word {E : Type} (keep : E → Prop) [DecidablePred keep]
    (D : E → Type) (y : ∀ e,D e) :
    Equiv.piEquivPiSubtypeProd keep D y =
      ((fun e : Subtype keep => y e.val),(fun e : {e // ¬ keep e} => y e.val)) := rfl

/-- Before applying any spin word, the typed fibre has exactly the
local function supplied to its constructor. -/
theorem typedFibre_data_read [CommSemiring K] :
    (B.typedFibre edge x h hal T Q reg M).data =
      B.fibreLocalData edge x h hal T reg M := rfl

/-- Evaluating that fixed local function on the split axis word reads
the same three arguments as restricting the original word. -/
theorem typedFibre_contribution [CommSemiring K] (y : ∀ e,B.axisCarrier x e) (u : Ω × V) :
    let F := B.typedFibre edge x h hal T Q reg M
    let e := Equiv.piEquivPiSubtypeProd (B.axisRetained edge x) (B.axisCarrier x)
    F.data u (fun i => (e y).1 (F.p ⟨u,i⟩).1)
        (fun j => (e y).2 (F.q (⟨u,j⟩,false)).1) (fun j => (e y).2 (F.q (⟨u,j⟩,true)).1) =
      B.fibreLocalData edge x h hal T reg M u
        (fun i => y (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val)
        (fun j => y (B.pureEnds edge x h hal T (⟨u,j⟩,false)).1.val)
        (fun j => y (B.pureEnds edge x h hal T (⟨u,j⟩,true)).1.val) := by
  dsimp only
  simp only [typedFibre,split_axis_word]
  rfl

end Holant.Pauli.Sites.Selection.Plan.Viewed
