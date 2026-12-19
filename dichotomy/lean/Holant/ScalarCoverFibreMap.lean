import Holant.ScalarCoverFibre


/-! The register and pure sums for a compatible cover occupation are the
actual value of its solver fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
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
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {K : Type}

variable {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) K)
  (reg : ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → K)
  (M : ∀ p : CoverPair x T, ResiduePair x T p)

omit [DecidableEq Ω] in
/-- Reduction of the registered and pure numerical tables commutes with
the renumbered physical contraction. -/
theorem solverFibre_map_value [CommSemiring K] {K' : Type} [Field K'] (u : K →+* K') :
    (B.solverFibre edge x h hal T (fun e j => (Q e j).map u)
        (fun v x => u (reg v x)) (fun p => (M p).map u)).value =
      u (B.typedFibre edge x h hal T Q reg M).value := by
  let F := B.typedFibre edge x h hal T Q reg M
  let J := B.typedFibre edge x h hal T (fun e j => (Q e j).map u)
    (fun v x => u (reg v x)) (fun p => (M p).map u)
  calc
    J.fibre.value = J.value := J.fibre_value
    _ = u F.value := by
      unfold TypedFibre.value
      simp only [map_sum,map_prod]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      refine Finset.prod_congr rfl fun v _ => ?_
      let r (i : retained x v) := a (B.fibreKeptEnds edge x h hal ⟨v,i⟩).1
      let s (j : (T v).ready.LeftOut (retained x v)) := b (B.pureEnds edge x h hal T (⟨v,j⟩,false)).1
      let t (j : (T v).ready.LeftOut (retained x v)) := b (B.pureEnds edge x h hal T (⟨v,j⟩,true)).1
      change B.fibreLocalData edge x h hal T (fun w z => u (reg w z)) (fun p => (M p).map u) v r s t =
        u (B.fibreLocalData edge x h hal T reg M v r s t)
      simp only [fibreLocalData,map_prod,map_mul,Matrix.map_apply]

omit [DecidableEq Ω] in
theorem solverFibre_value_labels [Field K]
    (R : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) K) :
    (B.solverFibre edge x h hal T Q reg M).value = (B.solverFibre edge x h hal T R reg M).value := by
  let L := B.typedFibre edge x h hal T Q reg M
  let J := B.typedFibre edge x h hal T R reg M
  calc
    L.fibre.value = L.value := L.fibre_value
    _ = J.value := rfl
    _ = J.fibre.value := J.fibre_value.symm

end Holant.Pauli.Sites.Selection.Plan.Viewed
