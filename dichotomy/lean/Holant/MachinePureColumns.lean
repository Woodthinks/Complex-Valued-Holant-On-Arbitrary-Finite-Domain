import Holant.MachinePureTransfer

/-!
# Descent of a line projection by its columns

The matrix entries and the two states are the only objects needed
over the common ring. The chosen representatives of the lines may
have arbitrary denominators or belong to a larger field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {R K L X : Type} [CommRing R] [Field K] [Field L] [Fintype X]

def Thin {Y k : Type} [CommRing k] (P : Matrix Y Y k) :=
  ∀ i j a b, P i a * P j b = P i b * P j a

theorem Pair.thin [DecidableEq X] {P : Matrix (X × X) (X × X) K}
    {A B : Matrix X X K} {c : K} (h : Pair P A B c) : Thin P := by
  intro i j a b
  rw [h.rep]
  simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  ac_rfl

theorem Thin.specialize {Y : Type} (u : R →+* L) (hu : Function.Injective u)
    (ρ : R →+* K) {P : Matrix Y Y R} (h : Thin (P.map u)) : Thin (P.map ρ) := by
  intro i j a b
  simp only [Matrix.map_apply,← map_mul]
  exact congrArg ρ (hu (by rw [map_mul,map_mul]; exact h i j a b))

def sample {k : Type} (P : Matrix (X × X) (X × X) k) (a : X × X) :=
  Matrix.of (fun i j => P (i,j) a)

theorem sampling {P : Matrix (X × X) (X × X) K} (hp : P * P = P)
    (a : X × X) : P *ᵥ flat (sample P a) = flat (sample P a) := by
  funext x
  exact congrArg (fun M => M x a) hp

theorem Thin.column [Nonempty X] {P : Matrix (X × X) (X × X) K}
    (h : Thin P) {M : Matrix X X K} (live : P *ᵥ flat M = flat M) :
    ∃ a, ∃ c : K, M = c • sample P a := by
  by_cases hz : P = 0
  · rw [hz,Matrix.zero_mulVec] at live
    refine ⟨Classical.arbitrary _,0,?_⟩
    rw [zero_smul]
    exact Matrix.ext fun i j => congrFun live.symm (i,j)
  obtain ⟨i,a,hne⟩ : ∃ i a, P i a ≠ 0 := by
    by_contra! he
    exact hz (Matrix.ext he)
  refine ⟨a,flat M i / P i a,?_⟩
  ext j k
  change flat M (j,k) = flat M i / P i a * P (j,k) a
  rw [div_mul_eq_mul_div,eq_div_iff hne,← live]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by
    rw [mul_right_comm,mul_right_comm (P i b),h (j,k) i b a,mul_comm (P (j,k) a)]

end Holant.Oracle.Chart.Weyl
