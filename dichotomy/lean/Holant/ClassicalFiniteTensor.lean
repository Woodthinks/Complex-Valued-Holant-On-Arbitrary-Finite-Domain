import Holant.ClassicalFiniteBasis
import Holant.ClassicalKron
import Holant.MachineWeylPhysical
import Holant.MachineWeylTensor

/-!
# Tensor products of normalized local systems

The joint product basis stays orthogonal, and its exponent is bounded
independently of the number of factors. The eigenline test is invariant
under the chosen local changes of coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge Change Quadratic
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {X G : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (G i)]
  [∀ i, AddCommGroup (G i)] (T : ∀ i, Projective (X i) (G i))
  (V : ∀ i, Rot (X i)) (c : ∀ i, G i → ℂ)

def joint (a : Config G) : Op (Config X) :=
  kron (fun i => (T i).operator (V i) (c i) (a i))

def frame : Op (Config X) := kron (fun i => (V i).val)

include T in
theorem card : Fintype.card (Config G) = Fintype.card (Config X)^2 := by
  simp only [Config,Fintype.card_pi,fun i => (T i).cardinality,Finset.prod_pow]

theorem frame_unit : (frame V)ᴴ * frame V = 1 :=
  kron_iso _ (fun i => Matrix.mem_unitaryGroup_iff'.mp (V i).property)

theorem frame_inverse : frame V * (frame V)ᴴ = 1 :=
  mul_eq_one_comm.mp (frame_unit V)

variable {T V c} {M : Menu} (h : ∀ i, (T i).Located M (V i) (c i))

include h in
theorem orthogonal : Orthogonal (joint T V c) := by
  intro a b
  rw [joint,joint,kron_star,kron_mul]
  have trace_k (B : ∀ i, Op (X i)) : trace (kron B) = ∏ i, trace (B i) := by
    simp only [Matrix.trace,kron,Matrix.diag_apply,Matrix.of_apply,Fintype.prod_sum]
  rw [trace_k]
  simp only [fun i => (h i).orthogonal (a i) (b i),Finset.prod_ite_zero,
    Finset.mem_univ,true_implies,Config,Fintype.card_pi,Nat.cast_prod,funext_iff]

include h in
theorem order [∀ i, Nonempty (X i)] {d : ℕ} (hd : ∀ i, Fintype.card (X i) ≤ d)
    (a : Config G) :
    joint T V c a ^ (d^2 * d).factorial = 1 := by
  have u (n : ℕ) :
      joint T V c a ^ n = kron (fun i => (T i).operator (V i) (c i) (a i) ^ n) := by
    induction n with
    | zero => simp only [pow_zero,kron_one]
    | succ n ih =>
      rw [pow_succ,ih,joint,kron_mul]
      simp only [pow_succ]
  rw [u]
  simp only [fun i => (h i).exponent _ (hd i),kron_one]

include h in
omit [DecidableEq I] in
theorem joint_entries {b : ℕ} (hb : Fintype.card I ≤ b) (a : Config G) (x y : Config X) :
    joint T V c a x y ∈ (M.products b).values :=
  Menu.prod (u := fun i => (T i).operator (V i) (c i) (a i) (x i) (y i))
    (fun i => ((h i) (a i)).2.2.2 (x i) (y i)) hb

theorem tested [∀ i, Nonempty (X i)] {x y : Config X → ℂ}
    (ht : Oracle.Chart.Weyl.ProductTest (D := X) (fun i => (T i).lineProjector) x y)
    (a : Config G) :
    Follows (frame V *ᵥ x) (y ᵥ* (frame V)ᴴ) (joint T V c a) := by
  apply Follows.chart _ _ (frame_inverse V)
  have g : Follows x y (kron (fun i => (T i).U (a i))) :=
    ht _ fun i => ⟨a i,(T i).fixes _⟩
  have w : joint T V c a =
      frame V * ((∏ i, c i (a i)) • kron (fun i => (T i).U (a i))) * (frame V)ᴴ := by
    have m : (∏ i, c i (a i)) • kron (fun i => (T i).U (a i)) =
        kron (fun i => c i (a i) • (T i).U (a i)) := by
      ext j k
      simp only [kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
    rw [m,frame,kron_star,kron_mul,kron_mul]
    rfl
  rw [w,← Matrix.mul_assoc,← Matrix.mul_assoc,frame_unit,one_mul,
    Matrix.mul_assoc,frame_unit,mul_one]
  exact g.scaled _

end FiniteForm

end Holant.Pauli

