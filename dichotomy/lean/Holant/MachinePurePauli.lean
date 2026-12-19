import Holant.MachinePureDensity
import Holant.MachinePureWeight
import Holant.MachinePureCollect
import Holant.MachineWeylPresentation
import Holant.MachineWeylTensor

/-!
# The expectation test after removing unregistered pairs

For every retained set, the original physical density and the individual
resolved Pauli controls suffice to certify all the product eigenline
equations on the live factor. The test permits arbitrary representatives
in each of the local lines.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli
open Matrix Channel Cook.Directed Change Quadratic Oracle.Chart.Weyl

namespace Projective
variable {I : Type} [Fintype I] [DecidableEq I] {D G : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i, Projective (D i) (G i))

theorem local_lines {v : Config D → ℂ} {c : ℂ}
    (norm : (c • star v) ⬝ᵥ v = 1)
    (h : (batch T).DensityTest (c • vecMulVec v (star v))) :
    ProductTest (fun i => (T i).lineProjector) v (c • star v) := by
  intro M hm
  choose j hj using hm
  choose a ha using fun i => ((T i).line_pair (j i)).image (hj i)
  have e : Oracle.Chart.Weyl.kron M = (∏ i, a i) • (batch T).U j := by
    ext x y
    change (∏ i, M i (x i) (y i)) = (∏ i, a i) * ∏ i, (T i).U (j i) (x i) (y i)
    simp only [ha,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [e]
  exact ((batch T).follow norm h j).scaled _

end Projective

namespace Change.Ready.Retained

variable {C D I : Type} [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
  {P : ∀ i, Placement C D (B i)} {s : Finset I} {f : Config B → ℂ}
  {h : Ready f} (r : h.Retained s) (Q : h.Family) {z : Config B}
  {G : s → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i : s, Projective (B i) (G i))

theorem product_test (H : Physical S)
    (hg : ∀ i : s, ((Physical.matrices (P i)).pair (Physical.matrices (P i))).Allows S
      (Register.control (T i).lineProjector (T i).lineProjector))
    (hf : Assembly.Available P S f) (hz : f z ≠ 0) :
    ProductTest (D := fun i : s => B i) (fun i => (T i).lineProjector)
      (r.registered Q z) (r.mass Q • star (r.registered Q z)) := by
  have t := Assembly.tested P s T H hg hf
  rw [r.density Q hz] at t
  exact Projective.local_lines (D := fun i : s => B i) T (r.norm Q hz) t

end Change.Ready.Retained
end Holant.Pauli
