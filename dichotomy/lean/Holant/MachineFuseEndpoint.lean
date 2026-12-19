import Holant.MachineFuseMarginal
import Holant.MachineFuseProduct
import Holant.MachineFuseTest
import Holant.MachinePurePauli

/-!
# Product-line tests for a retained family inside a physical history

All variables may live in a single isometric corner. No lifting
of the individual factors to independent physical wires is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Physical Change Slot Slot.Hilbert
open scoped Kronecker
open Oracle.Chart.Weyl

variable {C D X I : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
  {P : Placement C D X} {h : History S} {s : Finset I} {f : Config B → ℂ}
  {V : Matrix X (Config B) ℂ}
  {G : s → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i : s, Projective (B i) (G i))
  (H : Physical S) (hv : Vᴴ * V = 1)
  (hf : h.Has P (expand V (vecMulVec f (star f))))
  (hg : ∀ i : s, h.Has ((matrices P).pair (matrices P))
    (expand (lift (chart V i.val) ⊗ₖ lift (chart V i.val))
      (Register.control (T i).lineProjector (T i).lineProjector)))

include H hv hf hg in
theorem batch_test [Nonempty s] :
    (Projective.batch (D := fun i : s => B i) T).DensityTest
      (reduced f (Bundle.view B s)) :=
  shifted H _ (jointView_iso V s hv) (compound H T hv hg) hf _ (seen s f hv)

include H hv hf hg in
theorem product_test {e : Ready f} (r : e.Retained s) (Q : e.Family)
    {z : Config B} (hz : f z ≠ 0) :
    ProductTest (D := fun i : s => B i) (fun i => (T i).lineProjector)
      (r.registered Q z) (r.mass Q • star (r.registered Q z)) := by
  cases isEmpty_or_nonempty s with
  | inl empty =>
    intro M _ _
    have hm : M = (fun _ => 1) := funext fun i => isEmptyElim i
    rw [hm,Oracle.Chart.Weyl.kron_one,Matrix.one_mulVec,r.norm Q hz,one_smul]
  | inr live =>
    have t := batch_test T H hv hf hg
    rw [r.density Q hz] at t
    exact Projective.local_lines (D := fun i : s => B i) T (r.norm Q hz) t

end Holant.Pauli.History
