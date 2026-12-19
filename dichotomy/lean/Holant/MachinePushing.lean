import Holant.MachineFrame

/-!
# The push equations under changes of coordinates

These are equations on the given ket alone. The second endomorphism
acts on the second output index. Any invertible frame on that index,
on the first index, or on the entire complementary system leaves the
solution space invariant up to the first change of coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
open Matrix
open scoped Kronecker

variable {X Y Z X' Y' Z' k : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] [DecidableEq Y']
  [Field k]

def Pushed (F : Matrix (X × Y) Z k) (D : Matrix X X k) : Prop :=
  ∃ E : Matrix Y Y k, (D ⊗ₖ (1 : Matrix Y Y k)) * F = ((1 : Matrix X X k) ⊗ₖ E) * F

namespace Pushed

variable {D : Matrix X X k} {F : Matrix (X × Y) Z k}
variable {U : Matrix X' X k} {V : Matrix X X' k} {S : Matrix Y' Y k} {T : Matrix Y Y' k}

omit [Fintype Z'] in
theorem forward (h : Pushed F D) (vu : V * U = 1) (ts : T * S = 1) (P : Matrix Z Z' k) :
    Pushed ((U ⊗ₖ S) * F * P) (U * D * V) := by
  obtain ⟨E,g⟩ := h
  refine ⟨S * E * T,?_⟩
  have l : ((U * D * V) ⊗ₖ (1 : Matrix Y' Y' k)) * (U ⊗ₖ S) =
      (U ⊗ₖ S) * (D ⊗ₖ (1 : Matrix Y Y k)) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc,vu,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
  have r : ((1 : Matrix X' X' k) ⊗ₖ (S * E * T)) * (U ⊗ₖ S) =
      (U ⊗ₖ S) * ((1 : Matrix X X k) ⊗ₖ E) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc,ts,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
  simp only [← Matrix.mul_assoc,l,r]
  rw [Matrix.mul_assoc (U ⊗ₖ S),g]
  simp only [Matrix.mul_assoc]

theorem equivalent [DecidableEq Z] (uv : U * V = 1) (vu : V * U = 1)
    (st : S * T = 1) (ts : T * S = 1) {P : Matrix Z Z' k} {Q : Matrix Z' Z k}
    (pq : P * Q = 1) :
    Pushed ((U ⊗ₖ S) * F * P) (U * D * V) ↔ Pushed F D := by
  refine ⟨?_,fun h => h.forward vu ts P⟩
  intro h
  have r := h.forward uv st Q
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
    vu,ts,Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_assoc,pq,Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,vu,Matrix.one_mul,Matrix.mul_assoc,vu,Matrix.mul_one] at r

end Pushed
end Holant.Oracle.Chart
