import Holant.ScalarCoverFibre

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

private theorem sum_reindexed {Y : Type} [Fintype Y] [CommSemiring K]
    (F : TypedFibre K) (e : Y ≃ ((∀ j,F.A j) × (∀ j,F.N j))) :
    F.value = ∑ y,∏ v,F.data v (fun i => (e y).1 (F.p ⟨v,i⟩).1)
      (fun j => (e y).2 (F.q (⟨v,j⟩,false)).1) (fun j => (e y).2 (F.q (⟨v,j⟩,true)).1) := by
  let f (w : (∀ j,F.A j) × (∀ j,F.N j)) :=
    ∏ v, F.data v (fun i => w.1 (F.p ⟨v,i⟩).1) (fun j => w.2 (F.q (⟨v,j⟩,false)).1)
      (fun j => w.2 (F.q (⟨v,j⟩,true)).1)
  exact (Fintype.sum_prod_type f).symm.trans
    (Fintype.sum_equiv e (fun y => f (e y)) f (fun _ => rfl)).symm

/-- Replace the two independent spin words by their common axis assignment. -/
abbrev typedFibre_reindexed [CommSemiring K] :=
  sum_reindexed (B.typedFibre edge x h hal T Q reg M)
    (Equiv.piEquivPiSubtypeProd (B.axisRetained edge x) (B.axisCarrier x))

end Holant.Pauli.Sites.Selection.Plan.Viewed
