import Holant.SixPolar

/-! A separated frame overlap supplies the trace and multiplication
rules of a shared leg with arbitrary spectator weights. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y I J K : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype K]


variable (F G : I → Matrix X J ℂ) (p q : I → ℂ) (N : Op J)

def link (i : I × I) : Op X :=
  (p i.1 * q i.2) • (F i.1 * N * (G i.2)ᴴ)

omit [Fintype X] [Fintype I] in
theorem link_entry (i : I × I) (x y : X) :
    link F G p q N i x y =
      ∑ d, ∑ b, p i.1 * q i.2 * (F i.1 x b * N b d * star (G i.2 y d)) := by
  simp only [link,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,
    sum_mul,mul_sum]

omit [Fintype I] in
theorem link_law {A : Op I} {B : Op J}
    (h : ∀ s t, (G s)ᴴ * F t = A s t • B) :
    ProductLaw (link F G p q N) := by
  refine ⟨Matrix.of (fun s t => q s * p t * A s t),trace (B * N),
    fun x y => (p x * q y) • (F x * N * B * N * (G y)ᴴ),?_,?_⟩
  · intro i
    simp only [link,Matrix.of_apply,Matrix.trace_smul,smul_eq_mul]
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    ring
  intro i j
  simp only [link,Matrix.of_apply,Matrix.smul_mul,Matrix.mul_smul]
  rw [Matrix.mul_assoc _ (G i.2)ᴴ,← Matrix.mul_assoc (G i.2)ᴴ,← Matrix.mul_assoc (G i.2)ᴴ,h]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
  congr 1
  ring

omit [Fintype I] in
theorem link_zero {I' : Type} (F' G' : I' → Matrix X K ℂ) (p' q' : I' → ℂ) (N' : Op K)
    (h : ∀ s t, (G s)ᴴ * F' t = 0) (i : I × I) (j : I' × I') :
    link F G p q N i * link F' G' p' q' N' j = 0 := by
  simp only [link,Matrix.smul_mul,Matrix.mul_smul]
  rw [Matrix.mul_assoc _ (G i.2)ᴴ,← Matrix.mul_assoc (G i.2)ᴴ,← Matrix.mul_assoc (G i.2)ᴴ,
    h,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,smul_zero,smul_zero]

end Holant.Six
