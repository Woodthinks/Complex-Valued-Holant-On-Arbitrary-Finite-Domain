import Holant.ScalarCoverFibreRowEvaluation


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

private theorem full_product {L J : Type} [CommMonoid L] [Fintype J]
    {v a b : L} {f : J → L} (full : v = a * ∏ j,f j) (read : a = b)
    (g : J → L) (entries : ∀ j,f j = g j) :
    b * ∏ j,g j = v :=
  (full.trans (rowProduct_transport id (fun s : Finset J => fun h : J → L => s.prod h)
    read (rfl : (Finset.univ : Finset J) = Finset.univ) (funext entries))).symm

/-- Read every local entry at the axis assignment, then multiply the pair entries. -/
abbrev fibreLocalData_full_row [CommSemiring K]
    (y : ∀ e,B.axisCarrier x e) (u : Ω × V) :=
  let z := B.axisRows edge x h y u
  full_product (J:=(T u).ready.LeftOut (retained x u))
    (B.fibreLocalData_evaluation edge x h hal T reg M u
      (fun i => y (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val)
      (fun j => y (B.pureEnds edge x h hal T (⟨u,j⟩,false)).1.val)
      (fun j => y (B.pureEnds edge x h hal T (⟨u,j⟩,true)).1.val))
    (congrArg (reg u) (funext (B.fibreRegArg_full_row edge x h hal y u)))
    (fun j => M ⟨u,j⟩ (z j.val.val.1) (z j.val.val.2))
    (fun j => congrArg₂ (fun a b => M ⟨u,j⟩ a b)
      (B.pureFirstArg_full_row edge x h hal T y ⟨u,j⟩)
      (B.pureLastArg_full_row edge x h hal T y ⟨u,j⟩))

end Holant.Pauli.Sites.Selection.Plan.Viewed
