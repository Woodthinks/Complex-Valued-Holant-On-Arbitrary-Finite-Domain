import Holant.ScalarWireAction
import Holant.ClassicalUnitNormalize

/-! The product of the local line expectations is a scalar table in
the same classical family as the physical labels and route controls.
Unit local normalization masses may be divided out within that family. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section
namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Pauli.Change Pauli.Assembly Cook.Directed
open ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D W E σ F : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] {L : σ → Type} [∀ a,Fintype (L a)]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  (pin : (Σ v,I v) ≃ E × Bool) (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)
  (f : ∀ v,(I v → D) → ℂ) {J : E → Type} [∀ e,Fintype (J e)] [∀ e,DecidableEq (J e)]

def lineProduct (M : ∀ e,J e → Channel.Op D) (j : ∀ e,J e) : ℂ :=
  ∏ v, ∑ x : I v → D, ∑ y : I v → D, star (f v x) * f v y *
    ∏ i : I v, let e := (pin ⟨v,i⟩).1
      if (pin ⟨v,i⟩).2 then star (M e (j e) (x i) (y i)) else M e (j e) (x i) (y i)

omit [∀ e,DecidableEq (J e)] in
theorem lineProduct_weighted_has (H : Pauli.Physical S) (h : Tied pin P Q)
    (hf : ∀ v,Available (Q v) S (f v)) (M : ∀ e,J e → Channel.Op D)
    (weight : ∀ e,J e → ℂ)
    (b : ∀ e,Code S (Pauli.Physical.matrices (P e)) (fun j => weight e j • Channel.outer (M e j)))
    (A : Catalog S L) {s : F → σ} (choice : Tuple L s → ∀ e,J e)
    (reads : Reads S (A.place s) (A.sectors s) (arena (fun e => Pauli.Physical.matrices (P e)))
      (family (fun e j => weight e j • Channel.outer (M e j))) choice) :
    (A.family H).has s (fun x => (∏ e,weight e (choice x e)) * lineProduct pin f M (choice x)) := by
  have g := wire_readout pin P Q f H h hf b
  have hline (j : ∀ e,J e) :
      trace (family (fun e j => Placement.wireAction (weight e j • Channel.outer (M e j))) j *
        wireDensity pin f) = (∏ e,weight e (j e)) * lineProduct pin f M j := by
    have hs : family (fun e j => Placement.wireAction (weight e j • Channel.outer (M e j))) j =
        (∏ e,weight e (j e)) • (kron (fun e => Placement.wireAction (Channel.outer (M e (j e))))) := by
      ext x y
      change (∏ e,weight e (j e) * Placement.wireAction (Channel.outer (M e (j e))) (x e) (y e)) = _
      rw [Finset.prod_mul_distrib]
      rfl
    rw [hs,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    exact congrArg (_ * ·) (wire_expectation pin f (fun e => M e (j e)))
  simp only [hline] at g
  have code : Code S (arena (fun e => Pauli.Physical.matrices (P e)))
      (family (fun e j => weight e j • Channel.outer (M e j))) :=
    ⟨family_sectors (fun e => (b e).sectors),copied_family H (fun e => (b e).copy)⟩
  exact A.signal H code reads g

end Holant.Many.Local
