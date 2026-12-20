import Holant.ScalarCoverFibreContraction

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

theorem typedFibre_full_rows [CommSemiring K]
    (G : ∀ u : Ω × V, Config (W.Row u.2 (x u.1 u.2).val) → K)
    (localRows : ∀ u y, G u y = reg u (fun i => y i.val) *
      pureLocalProduct x T M u y) :
    (B.typedFibre edge x h hal T Q reg M).value =
      ∑ y : ∀ e, B.axisCarrier x e, ∏ u, G u (B.axisRows edge x h y u) := by
  rw [B.typedFibre_axis edge x h hal T Q reg M]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl
    fun u _ => (localRows u (B.axisRows edge x h y u)).symm

theorem solverFibre_full_rows [Field K]
    (G : ∀ u : Ω × V, Config (W.Row u.2 (x u.1 u.2).val) → K)
    (localRows : ∀ u y, G u y = reg u (fun i => y i.val) *
      pureLocalProduct x T M u y) :
    (B.solverFibre edge x h hal T Q reg M).value =
      ∑ y : ∀ e, B.axisCarrier x e, ∏ u, G u (B.axisRows edge x h y u) :=
  (B.typedFibre edge x h hal T Q reg M).fibre_value.trans
    (B.typedFibre_full_rows edge x h hal T Q reg M G localRows)

end Holant.Pauli.Sites.Selection.Plan.Viewed
