import Holant.ScalarCoverFibreRegisterData


/-! Retained coordinates of the solver load before specializing the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 170000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

private theorem load_neq {K : Type} [Zero K] {a b c : K}
    (read : a ≠ 0 ↔ b ≠ 0) (coord : b = c) : a ≠ 0 ↔ c ≠ 0 := by
  rw [← coord]
  exact read

private theorem sum_prod_instances {U V K : Type} [CommSemiring K]
    {u u' : Fintype U} {v v' : Fintype V} (f : U → V → K) :
    ((@Finset.univ U u).sum fun a => (@Finset.univ V v).prod (f a)) =
    ((@Finset.univ U u').sum fun a => (@Finset.univ V v').prod (f a)) := by
  cases Subsingleton.elim u u'
  cases Subsingleton.elim v v'
  rfl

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

open Quadratic.Mixed Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

set_option maxHeartbeats 145000 in
theorem solverFibre_load_support [Field K]
    (z : (B.solverFibre edge x h hal T Q reg M).Marks)
    (live : (B.solverFibre edge x h hal T Q reg M).valid z) :
    ((B.solverFibre edge x h hal T Q reg M).load z).value ≠ 0 ↔
      (∑ y : B.KeptWord edge x, ∏ u : Ω × V, reg u (B.keptRow edge x h hal y u)) ≠ 0 := by
  refine load_neq (typed_load_support (B.typedFibre edge x h hal T Q reg M)
    (B.selectedReg edge x h hal reg) (B.selectedReg_data edge x h hal T reg M) z live) ?_
  refine Eq.trans ?_ (B.selectedReg_sum edge x h hal reg)
  exact sum_prod_instances (U := B.KeptWord edge x) (V := Ω × V)
    (fun y u => B.selectedReg edge x h hal reg u (fun i => y (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1))

end Holant.Pauli.Sites.Selection.Plan.Viewed
