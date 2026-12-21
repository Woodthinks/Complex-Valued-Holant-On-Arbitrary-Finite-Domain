import Framework.Trace
import Mathlib.LinearAlgebra.Matrix.Vec

/-! Character separation by averaging, including actions on a proper
idempotent summand. No choice of unitary coordinates is required. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.FiniteAction
open Matrix
open scoped Kronecker
variable {G D L : Type} [Group G] [Fintype G]
  [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

def Law (A : G → Matrix D D ℂ) := ∀ g h, A g * A h = A (g*h)

structure Arrow (A : G → Matrix D D ℂ) (B : G → Matrix L L ℂ)
    (X : Matrix D L ℂ) : Prop where
  left : A 1 * X = X
  right : X * B 1 = X
  map : ∀ g, A g * X = X * B g

def avg (f : G → Matrix D L ℂ) := (Fintype.card G : ℂ)⁻¹ • ∑ g, f g

variable {A : G → Matrix D D ℂ} {B : G → Matrix L L ℂ}

omit [DecidableEq D] [DecidableEq L] [Fintype D] [Fintype L] in
theorem avg_const (X : Matrix D L ℂ) : avg (fun _ : G => X) = X := by
  have h : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ h]

omit [DecidableEq D] [DecidableEq L] in
theorem averaging (a : Law A) (b : Law B) (X : Matrix D L ℂ) :
    Arrow A B (avg fun g => A g * X * B g⁻¹) := by
  constructor
  · rw [avg,Matrix.mul_smul,Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, a _ _,one_mul]
  · rw [avg,Matrix.smul_mul,Matrix.sum_mul]
    simp only [Matrix.mul_assoc, b _ _,mul_one]
  · intro h
    rw [avg,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    simp only [Equiv.coe_mulLeft, ← Matrix.mul_assoc, a _ _, _root_.mul_inv_rev]
    rw [Matrix.mul_assoc _ (B _), b _ _,mul_assoc,inv_mul_cancel,mul_one]

def fixed (A : G → Matrix D D ℂ) (B : G → Matrix L L ℂ) :=
  avg fun g => (B g⁻¹)ᵀ ⊗ₖ A g

omit [DecidableEq D] [DecidableEq L] in
theorem apply_fixed (X : Matrix D L ℂ) :
    fixed A B *ᵥ X.vec = (avg fun g => A g * X * B g⁻¹).vec := by
  simp only [fixed,avg,smul_mulVec,sum_mulVec,kronecker_mulVec_vec,
    transpose_transpose,vec_smul,vec_sum]

omit [DecidableEq D] in
theorem fixed_idem (a : Law A) : fixed A A * fixed A A = fixed A A := by
  let Δ := fun g => (A g⁻¹)ᵀ ⊗ₖ A g
  have act (g h : G) : Δ g * Δ h = Δ (g*h) := by
    unfold Δ
    rw [← Matrix.mul_kronecker_mul,← transpose_mul,a _ _,a _ _,_root_.mul_inv_rev]
  have inv (g : G) : Δ g * avg Δ = avg Δ := by
    rw [avg,Matrix.mul_smul,Matrix.mul_sum]
    simp only [act]
    exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) Δ)
  change avg Δ * avg Δ = avg Δ
  conv => lhs; lhs; unfold avg
  rw [Matrix.smul_mul,Matrix.sum_mul]
  simp only [inv]
  exact avg_const (G := G) _

omit [DecidableEq D] [DecidableEq L] in
theorem trace_fixed (ht : ∀ g, trace (A g) = trace (B g)) :
    trace (fixed A B) = trace (fixed A A) := by
  simp only [fixed,avg,trace_smul,trace_sum,trace_kronecker,trace_transpose,ht]

theorem common_arrow (a : Law A) (b : Law B)
    (ht : ∀ g, trace (A g) = trace (B g)) (hn : A 1 ≠ 0) :
    ∃ X ≠ (0 : Matrix D L ℂ), Arrow A B X := by
  by_contra! h
  have eq : fixed A B = 0 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    let X : Matrix D L ℂ := Matrix.of fun x y => if (y,x)=(k,l) then 1 else 0
    have hx : X.vec = Pi.single (k,l) 1 := by
      ext ⟨s,t⟩
      simp [X,Matrix.vec,Pi.single_apply]
    have hz : (avg fun g => A g * X * B g⁻¹) = 0 := by
      by_contra he
      exact h _ he (averaging a b X)
    have he := apply_fixed (A := A) (B := B) X
    rw [hx,Matrix.mulVec_single_one,hz,Matrix.vec_zero] at he
    exact congrFun he (i,j)
  have h0 := idempotent_of_trace_zero (E := fixed A A) (fixed_idem a)
    (by rw [← trace_fixed ht, eq,trace_zero])
  have hv := apply_fixed (A := A) (B := A) (A 1)
  simp only [a _ _,mul_one,mul_inv_cancel,h0,Matrix.zero_mulVec,avg_const] at hv
  exact hn (Matrix.vec_eq_zero_iff.mp hv.symm)

end Holant.Framework.FiniteAction
