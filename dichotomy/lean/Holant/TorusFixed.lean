import Holant.TorusKron
import Holant.SharedProjection

/-! Orthogonal projection onto the local response space intertwines the
infinitesimal action of each Hermitian symmetry of the array. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus
variable (Y : ∀ i, Op (K i)) (u v : Config K → ℂ)

def total (Y : ∀ i, Op (K i)) (u : Config K → ℂ) :=
  ∑ j, slot (one K j) (Y j) u

omit [∀ i, DecidableEq (K i)] in
theorem local_symm (j : I) (h : (Y j).IsHermitian) :
    star (slot (one K j) (Y j) u) ⬝ᵥ v = star u ⬝ᵥ slot (one K j) (Y j) v := by
  simp only [dotProduct,Pi.star_apply,slot,star_sum,star_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have he : star (kernel (one K j) (Y j) b a) = kernel (one K j) (Y j) a b := by
    have er : (∀ i ∈ ({j} : Finset I)ᶜ, b i = a i) ↔ ∀ i ∈ ({j} : Finset I)ᶜ, a i = b i :=
      forall_congr' fun _ => forall_congr' fun _ => eq_comm
    unfold kernel
    simp only [er,apply_ite star,star_zero]
    have e : star (Y j ((one K j).read b) ((one K j).read a)) =
        Y j ((one K j).read a) ((one K j).read b) := by
      rw [← Matrix.conjTranspose_apply,h.eq]
    rw [e]
  rw [he,mul_assoc]

omit [∀ i, DecidableEq (K i)] in
theorem total_symm (h : ∀ j, (Y j).IsHermitian) :
    star (total Y u) ⬝ᵥ v = star u ⬝ᵥ total Y v := by
  simp only [total,star_sum,sum_dotProduct,dotProduct_sum]
  exact sum_congr rfl fun j _ => local_symm Y u v j (h j)

omit [∀ i, DecidableEq (K i)] in
theorem total_slot (j : I) (M : Op (K j)) (h : total Y u = 0) :
    total Y (slot (one K j) M u) = slot (one K j) (Y j * M - M * Y j) u := by
  have e (f : I → Config K → ℂ) :
      slot (one K j) M (∑ i, f i) = ∑ i, slot (one K j) M (f i) := by
    funext a
    simp only [slot,Finset.sum_apply,mul_sum]
    rw [Finset.sum_comm]
  rw [← sub_zero (total Y _),← slot_zero (one K j) M,← h,total,total,e,← sum_sub_distrib,
    sum_eq_single_of_mem j (mem_univ j)]
  · rw [slot_sub,slot_mul,slot_mul]
  intro i _ hij
  rw [slot_commute _ _ _ (by simpa using hij),sub_self]

end Torus
end Holant.Pauli.Change
