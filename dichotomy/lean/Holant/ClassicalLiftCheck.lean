import Holant.ClassicalLiftSwap

/-!
# Conjugation and trace branches of one two-copy test

The same gate, built from position exchanges, is evaluated here on
both possible marginals. Its scalar is strictly positive when the
original amplitude is nonzero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

open Mixing

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D]

def test (R : Op (X × Y)) (F : Op (X × X)) (G : Op (Y × Y)) :=
  (turn ((R ⊗ₖ R) * across F G)).submatrix (weave X X Y Y) (weave X X Y Y)

theorem test_smul (R : Op (X × Y)) (F : Op (X × X)) (G : Op (Y × Y)) (z : ℂ) :
    test (z • R) F G = (z * z) • test R F G := by
  rw [test,test,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Matrix.smul_mul,turn_mul]
  rfl

theorem test_cut (R : Op (X × Y)) {P : Op X} {Q : Op Y} (hR : R * (P ⊗ₖ Q) = R)
    (F : Op (X × X)) (G : Op (Y × Y)) :
    test R F G = test R ((P ⊗ₖ P) * F) ((Q ⊗ₖ Q) * G) := by
  rw [test,test,← across_mul,diagonal,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,hR]

theorem test_product (P : Op X) (Q : Op Y) (F : Op (X × X)) (G : Op (Y × Y))
    (h : (P ⊗ₖ P) * F = F) (k : (Q ⊗ₖ Q) * G = G) :
    test (P ⊗ₖ Q) F G = turn F ⊗ₖ turn G := by
  rw [test,← diagonal,across_mul,h,k,turn_across]
  rfl

theorem test_zero (F : Op (X × X)) (G : Op (Y × Y)) :
    test 0 F G = 0 := by
  rw [test,Matrix.zero_kronecker,Matrix.zero_mul]
  rfl

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (C × D) ℂ}

theorem exposed_cut (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (M : Op (A × C)) :
    (expose U V M) * ((U * Uᴴ) ⊗ₖ (V * Vᴴ)) = expose U V M := by
  rw [expose,Channel.expand,Matrix.mul_assoc,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,hv,
    Matrix.one_mul,Matrix.one_mul]

theorem test_pure (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (W : Matrix A C ℂ)
    {F : Op (X × X)} {G : Op (Y × Y)}
    (hf : ((U * Uᴴ) ⊗ₖ (U * Uᴴ)) * F = localSwap U)
    (hg : ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) * G = localSwap V) :
    test (expose U V (shell W)) F G = shell (raw U * paired W W * (raw V)ᵀ) := by
  rw [test_cut _ (exposed_cut hu hv _) F G,hf,hg,test,invariant hu hv W,
    turn_simple _ (exposed_star U V W),← exposed_net]
  rfl

omit [Fintype X] [Fintype Y] in
theorem exposed_one (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) :
    expose U V 1 = (U * Uᴴ) ⊗ₖ (V * Vᴴ) := by
  change present U V 1 = _
  rw [← Matrix.one_kronecker_one,product,action_one,action_one]

theorem test_mixed [Nonempty B] [Nonempty D] (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
    {F : Op (X × X)} {G : Op (Y × Y)}
    (hf : ((U * Uᴴ) ⊗ₖ (U * Uᴴ)) * F = localSwap U)
    (hg : ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) * G = localSwap V) :
    test (expose U V 1) F G =
      ((Fintype.card B : ℂ) * Fintype.card D) • (space U ⊗ₖ space V) := by
  rw [exposed_one,test,← diagonal,across_mul,hf,hg,turn_across,localSwap,localSwap,turn_space,turn_space]
  change ((Fintype.card B : ℂ) • space U) ⊗ₖ ((Fintype.card D : ℂ) • space V) = _
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]

end Slot.Hilbert

end Holant.Pauli

