import Holant.MachineWeylDimension

/-!
# Inverse-transposed partner and projective separation

The character index changes sign on the dual port. With this sign
the two physical matrices are inverse transposes, including when
the chosen local basis is not unitary.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {G B D k : Type} [Field k] [Fintype G] [DecidableEq G]
  [AddCommGroup G] [AddCommGroup B]

theorem reciprocal (P : Characters G B k) (a : G) (b : B) :
    (P.action a b)ᵀ * P.action a (-b) = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (i+a) (Finset.mem_univ _)]
  · by_cases h : i = j
    · subst j
      simp [Characters.action,Characters.line,← Characters.left]
    simp [Characters.action,Characters.line,h]
  intro t _ ne
  simp [Characters.action,Characters.line,ne]

variable [Fintype B]

theorem separated (P : Characters G B k) (hb : (Fintype.card B : k) ≠ 0)
    (same : Fintype.card G = Fintype.card B)
    {a a' : G} {b b' : B} {c : k}
    (h : P.action a b = c • P.action a' b') : a = a' ∧ b = b' := by
  have t := congrArg (fun M : Matrix G G k => M a 0) h
  have e : a = a' := by
    by_contra n
    simp [Characters.action,Characters.line,n] at t
  subst a'
  have z : c = 1 := by simpa [Characters.action,Characters.line] using t.symm
  rw [z,one_smul] at h
  exact ⟨rfl,faithful P hb same (fun x => by
    simpa [Characters.action,Characters.line] using
      congrArg (fun M : Matrix G G k => M (x+a) x) h)⟩

variable [Fintype D] [DecidableEq D] {U : Matrix D G k} {V : Matrix G D k}
  {P : Characters G B k}

def op (P : Characters G B k) (U : Matrix D G k) (V : Matrix G D k) (z : G × B) :=
  U * P.action z.1 z.2 * V

def partner (P : Characters G B k) (U : Matrix D G k) (V : Matrix G D k) (z : G × B) :=
  Vᵀ * P.action z.1 (-z.2) * Uᵀ

omit [Fintype B] in
theorem paired (uv : U * V = 1) (vu : V * U = 1) (z : G × B) :
    (op P U V z)ᵀ * partner P U V z = 1 := by
  rw [op,partner,Matrix.transpose_mul,Matrix.transpose_mul]
  have v : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul,vu,Matrix.transpose_one]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (Vᵀ * _) Uᵀ Vᵀ,v,Matrix.mul_one,Matrix.mul_assoc Vᵀ (P.action _ _)ᵀ,
    reciprocal,Matrix.mul_one,← Matrix.transpose_mul,uv,Matrix.transpose_one]

omit [DecidableEq D] in
theorem distinct (vu : V * U = 1) (hb : (Fintype.card B : k) ≠ 0)
    (same : Fintype.card G = Fintype.card B) {z w : G × B} {c : k}
    (h : op P U V z = c • op P U V w) : z = w := by
  have e (a : G × B) : V * op P U V a * U = P.action a.1 a.2 := by
    rw [op,← Matrix.mul_assoc,← Matrix.mul_assoc,vu,Matrix.one_mul,Matrix.mul_assoc,
      vu,Matrix.mul_one]
  have t := congrArg (fun M => V * M * U) h
  rw [e,Matrix.mul_smul,Matrix.smul_mul,e] at t
  exact Prod.ext (separated P hb same t).1 (separated P hb same t).2

end Holant.Oracle.Chart.Weyl
