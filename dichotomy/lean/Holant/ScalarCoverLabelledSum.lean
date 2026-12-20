import Holant.ScalarCoverLabelledWords
import Holant.ScalarCoverFibreContraction

/-! Local factorizations across a fixed mask sector. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) {f : Input ℂ D I}
  (edge : C → Equiv.Perm Unit) (x : Unit → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

variable (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) k)
  (reg : ∀ u : Unit × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → k) (M : ∀ p : CoverPair x T, ResiduePair (K:=k) x T p)

private theorem scale_axis_sum {Y U L : Type} [sites : Fintype Y] [vertices : Fintype U] [CommSemiring L]
    {fy : Fintype Y} {fu : Fintype U}
    {a b : L} {g r : Y → U → L} (physical : (∑ y ∈ @Finset.univ Y sites,∏ u ∈ @Finset.univ U vertices,g y u) = a)
    (solver : b = ∑ y ∈ @Finset.univ Y fy,∏ u ∈ @Finset.univ U fu,r y u) (c : U → L)
    (localRows : ∀ y u,g y u = c u * r y u) :
    a = (∏ u ∈ @Finset.univ U vertices,c u) * b := by
  have hy : fy = sites := Subsingleton.elim _ _
  have hu : fu = vertices := Subsingleton.elim _ _
  subst fy fu
  rw [← physical,solver,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun u _ => localRows y u

set_option backward.isDefEq.respectTransparency true in
/-- Scale each vertex once, using its local equality on the actual axis
assignment. No choice of register labels affects the axis coordinates. -/
abbrev labelledSum_solverFibre (g : Input k D I) (c : Unit × V → k) :=
  scale_axis_sum (Y:=∀ e,B.axisCarrier x e) (U:=Unit × V)
    (fy:=by
      letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
      exact inferInstanceAs (Fintype (∀ e,B.axisCarrier x e)))
    (fu:=inferInstanceAs (Fintype (Unit × V)))
    (B.cover_labelledSum edge x h g)
    (by with_reducible exact B.solverFibre_axis edge x h hal T Q reg M) c

end Holant.Pauli.Sites.Selection.Plan.Viewed
