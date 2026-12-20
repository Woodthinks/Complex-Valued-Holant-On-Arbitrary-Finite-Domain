import Holant.ScalarCoverPureContraction
import Holant.KernelExact

/-! Split the solver value into the register trace and the pure
contraction. Both traces are taken in the residue field, so diagonal
weights on the pure matrices are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart
open scoped Classical

/-- A sum over the axis assignments does not depend on which decision
procedure built the enumeration of the finite function space. -/
private theorem align_axis_sum {Y L : Type} [AddCommMonoid L] (src dst : Fintype Y)
    {a : L} {g : Y → L} (read : a = ∑ y ∈ @Finset.univ Y src,g y) :
    a = ∑ y ∈ @Finset.univ Y dst,g y := by
  have same : src = dst := Subsingleton.elim _ _
  subst src
  exact read

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v,Occupied W f v)
  (h : ∀ q e,(B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u,CoverBlock (A:=A) (F:=F) x u)
  {K : Type} [Field K] {Γ : B.KeptWire edge x → Type} [∀ e,Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x,Γ e → Relay.Label (B.axisCarrier x e.val) K)
  (M : ∀ p : CoverPair x T,ResiduePair (K:=K) x T p)

set_option backward.isDefEq.respectTransparency true in
private abbrev solverFibre_common_axis
    (reg : ∀ u : Ω × V,Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → K) :=
  align_axis_sum (Y:=∀ e,B.axisCarrier x e) (L:=K)
    (by
      letI : DecidableEq Ω := fun a b => Classical.propDecidable (a = b)
      exact inferInstanceAs (Fintype (∀ e,B.axisCarrier x e)))
    (inferInstanceAs (Fintype (∀ e,B.axisCarrier x e)))
    (by with_reducible exact B.solverFibre_axis edge x h hal T Q reg M)

theorem solverFibre_split
    (reg : ∀ u : Ω × V,Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → K) :
    (B.solverFibre edge x h hal T Q reg M).value =
      (∑ y : B.KeptWord edge x,∏ u : Ω × V,reg u (B.keptRow edge x h hal y u)) *
        B.pureContraction edge x h hal T M := by
  let row (u : Ω × V) (z : Config (W.Row u.2 (x u.1 u.2).val)) :=
    reg u (fun i => z i.val) *
      ∏ j : (T u).ready.LeftOut (retained x u),M ⟨u,j⟩ (z j.val.val.1) (z j.val.val.2)
  let value (u : Ω × V) (y : ∀ e,B.axisCarrier x e) := row u (B.axisRows edge x h y u)
  let kept (u : Ω × V) (y : B.KeptWord edge x) := reg u (B.keptRow edge x h hal y u)
  let pure (p : CoverPair x T) (z : B.PureWord edge x) := B.purePairEntry edge x h hal T M z p
  have separate (y : ∀ e,B.axisCarrier x e) (u : Ω × V) :
      value u y = kept u (fun e => y e.val) *
        ∏ j : (T u).ready.LeftOut (retained x u),pure ⟨u,j⟩ (fun e => y e.val) := by
    have hpure (j : (T u).ready.LeftOut (retained x u)) :=
      B.purePairEntry_restrict edge x h hal T M y ⟨u,j⟩
    exact congrArg₂ (· * ·) (congrArg (reg u) (B.keptRow_restrict edge x h hal y u).symm)
      (Finset.prod_congr rfl fun j _ => hpure j)
  kernel_exact (B.solverFibre_common_axis edge x h hal T Q M reg).trans
    (ClassicalSum.Block.split_site_assignment_sum (D:=B.axisCarrier x)
      (J:=fun u => (T u).ready.LeftOut (retained x u)) (B.axisRetained edge x) value kept pure separate)

variable {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  (ν : Descent.Place K) (reg : IntegralRetainedTable ν x)
  {width : Fin m → ℕ} (spin : ∀ i,B.numberedRetainedCarrier edge x idx i ≃ Fin (width i))

theorem solverFibre_numbered :
    (B.solverFibre edge x h hal T Q (fun u y => ν.reduce (reg u y)) M).value =
      B.registerContraction edge x h hal idx ν reg spin * B.pureContraction edge x h hal T M :=
  (B.solverFibre_split edge x h hal T Q M (fun u y => ν.reduce (reg u y))).trans
    (congrArg (· * B.pureContraction edge x h hal T M) (B.registerContraction_eq edge x h hal idx ν reg spin))

end Holant.Pauli.Sites.Selection.Plan.Viewed
