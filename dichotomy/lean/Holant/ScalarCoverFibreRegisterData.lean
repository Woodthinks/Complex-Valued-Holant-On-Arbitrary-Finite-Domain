import Holant.ScalarCoverFibreRegisterWords


/-! Retained coordinates of the solver load before specializing the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 170000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

private theorem separated_product {A C : Type} [Mul C] (r : A → C) (c : C) :
    ∃ t, ∀ z, r z * c = r z * t := ⟨c,fun _ => rfl⟩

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

set_option maxHeartbeats 80000 in
omit [Fintype Ω] in
theorem selectedReg_data [CommSemiring K] (u : Ω × V)
    (s : ∀ j : (T u).ready.LeftOut (retained x u),
      B.axisCarrier x (B.pureEnds edge x h hal T (⟨u,j⟩,false)).1.val)
    (t : ∀ j : (T u).ready.LeftOut (retained x u),
      B.axisCarrier x (B.pureEnds edge x h hal T (⟨u,j⟩,true)).1.val) :
    ∃ c : K, ∀ r,B.fibreLocalData edge x h hal T reg M u r s t =
      B.selectedReg edge x h hal reg u r * c :=
  separated_product (B.selectedReg edge x h hal reg u) _

end Holant.Pauli.Sites.Selection.Plan.Viewed
