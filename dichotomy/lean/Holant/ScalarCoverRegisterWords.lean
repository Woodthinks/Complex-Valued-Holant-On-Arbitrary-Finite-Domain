import Holant.ScalarCoverRegisteredNumbering
import Holant.ScalarCoverPartition
import Holant.ScalarCoverFibreRegisterLoad

/-! Evaluation of a retained row before and after reindexing by physical spins. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart
open scoped Classical

private theorem load_sum_instances {U V L : Type} [CommSemiring L]
    {u u' : Fintype U} {v v' : Fintype V} (f : U → V → L) :
    ((@Finset.univ U u).sum fun a => (@Finset.univ V v).prod (f a)) ≠ 0 ↔
    ((@Finset.univ U u').sum fun a => (@Finset.univ V v').prod (f a)) ≠ 0 := by
  cases Subsingleton.elim u u'
  cases Subsingleton.elim v v'
  rfl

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

variable {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  (ν : Descent.Place K) (reg : IntegralRetainedTable ν x)
  {width : Fin m → ℕ} (spin : ∀ i,B.numberedRetainedCarrier edge x idx i ≃ Fin (width i))

/-- Evaluate the retained rows on a word of actual numbered spins. -/
def registerContraction : K :=
  ∑ y : ∀ i,Fin (width i),∏ u : Ω × V, B.numberedRetainedRow edge x h hal idx ν reg u
    (fun i => let j := (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1
              (spin j).symm (y j))

theorem registerContraction_eq :
    (∑ y : B.KeptWord edge x,∏ u : Ω × V,ν.reduce (reg u (B.keptRow edge x h hal y u))) =
      B.registerContraction edge x h hal idx ν reg spin := by
  refine (B.numberedRetainedValue_eq edge x h hal idx ν reg).trans ?_
  unfold registerContraction
  apply Fintype.sum_equiv (Equiv.piCongrRight spin)
  intro y
  refine Finset.prod_congr rfl fun u _ => ?_
  apply congrArg (B.numberedRetainedRow edge x h hal idx ν reg u)
  funext i
  exact ((spin _).symm_apply_apply _).symm

open Quadratic.Mixed Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

set_option maxHeartbeats 150000 in
theorem solverFibre_register_support
    (z : (B.solverFibre edge x h hal T Q (fun u y => ν.reduce (reg u y)) M).Marks)
    (live : (B.solverFibre edge x h hal T Q (fun u y => ν.reduce (reg u y)) M).valid z) :
    ((B.solverFibre edge x h hal T Q (fun u y => ν.reduce (reg u y)) M).load z).value ≠ 0 ↔
      B.registerContraction edge x h hal idx ν reg spin ≠ 0 := by
  rw [← B.registerContraction_eq edge x h hal idx ν reg spin]
  refine Iff.trans (B.solverFibre_load_support edge x h hal T Q
    (fun u y => ν.reduce (reg u y)) M z live) ?_
  exact load_sum_instances (U:=B.KeptWord edge x) (V:=Ω × V)
    (fun a u => ν.reduce (reg u (B.keptRow edge x h hal a u)))

end Holant.Pauli.Sites.Selection.Plan.Viewed
