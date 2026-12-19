import Holant.TorusKron
import Holant.TorusFrame

/-! Product coordinates on the original tensor and its support. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus
variable (Q : ∀ i, Rot (K i)) (g : Config K → ℂ)

def turn (Q : ∀ i, Rot (K i)) : (Config K → ℂ) →ₗ[ℂ] (Config K → ℂ) :=
  Matrix.mulVecLin (kron fun i => (Q i).valᴴ)

omit [∀ i, Nonempty (K i)] in
theorem back : kron (fun i => (Q i).val) *ᵥ turn Q g = g := by
  change kron _ *ᵥ (kron (fun i => (Q i).valᴴ) *ᵥ g) = _
  simp only [Matrix.mulVec_mulVec,kron_mul,unitary_right,kron_one,Matrix.one_mulVec]

omit [∀ i, Nonempty (K i)] in
theorem amplitude (z : ∀ i, K i → ℝ) (x : Config K) :
    turn Q (kron (fun i => realRotate (Q i) (z i)) *ᵥ g) x =
      ((∏ i, z i (x i) : ℝ) : ℂ) * turn Q g x := by
  have eq (i) : (Q i).valᴴ * realRotate (Q i) (z i) =
      diagonal (fun y => (z i y : ℂ)) * (Q i).valᴴ := by
    change _ * ((Q i).val * diagonal _ * (Q i).valᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rot_left,Matrix.one_mul]
  let D (i) := diagonal (fun y => (z i y : ℂ))
  change (kron (fun i => (Q i).valᴴ) *ᵥ (_ *ᵥ g)) x = _
  simp only [Matrix.mulVec_mulVec,kron_mul,eq]
  have he : kron (fun i => diagonal (fun y => (z i y : ℂ)) * (Q i).valᴴ) =
      kron D * kron (fun i => (Q i).valᴴ) := (kron_mul _ _).symm
  rw [he,← Matrix.mulVec_mulVec]
  change (kron D *ᵥ turn Q g) x = _
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem x (mem_univ _)]
  · simp [kron,D]
  intro y _ hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  rw [kron,Matrix.of_apply,prod_eq_zero (mem_univ i) (by simp [D,hi.symm]),zero_mul]

theorem slot_amplitude (i : I) (z : K i → ℝ) (x : Config K) :
    turn Q (slot (one K i) (realRotate (Q i) z) g) x = z (x i) * turn Q g x := by
  let a : ∀ j, K j → ℝ := Function.update (fun j => (1 : K j → ℝ)) i z
  let T := fun j => realRotate (Q j) (a j)
  have he : select T {i} = T := by
    funext j
    by_cases hj : j = i
    · subst j; simp [select]
    simp [select,T,a,hj,read_one]
  have hi : T i = realRotate (Q i) z := by simp [T,a]
  rw [← hi,slot_kron T,he]
  unfold T
  rw [amplitude,prod_eq_single_of_mem i (mem_univ _)]
  · simp [a]
  intro j _ hj
  simp [a,hj]

end Torus
end Holant.Pauli.Change
