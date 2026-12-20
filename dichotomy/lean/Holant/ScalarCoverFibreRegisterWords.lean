import Holant.ScalarCoverIntegralReduced
import Holant.ScalarCoverIntegralFibreLoad

/-! Retained coordinates of the solver load before specializing the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 170000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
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

def selectedReg (u : Ω × V) (r : ∀ i : retained x u,
    B.axisCarrier x (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val) : K :=
  reg u (fun i => B.fibreRegArg edge x h hal u i (r i))

theorem selectedReg_sum [CommSemiring K] :
    (∑ y : B.KeptWord edge x, ∏ u : Ω × V,
       B.selectedReg edge x h hal reg u (fun i => y (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1)) =
       ∑ y : B.KeptWord edge x, ∏ u : Ω × V, reg u (B.keptRow edge x h hal y u) := by
  let idx := Fintype.equivFin (B.KeptWire edge x)
  have letter (y : B.KeptWord edge x) (u : Ω × V) (i : retained x u) :
      B.fibreRegArg edge x h hal u i (y (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1) =
        B.keptRow edge x h hal y u i := by
    have move {d e : B.KeptWire edge x} (he : d = e) :
        Equiv.cast (congrArg (fun w : B.KeptWire edge x => B.axisCarrier x w.val) he) (y d) = y e := by
      subst e
      rfl
    let d := (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1
    exact (congrArg (B.fibreRegArg edge x h hal u i) (move (idx.symm_apply_apply d))).symm.trans
      (B.numberedRetainedRead_coord edge x h hal idx y u i)
  refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun u _ => ?_
  exact congrArg (reg u) (funext (letter y u))

end Holant.Pauli.Sites.Selection.Plan.Viewed
