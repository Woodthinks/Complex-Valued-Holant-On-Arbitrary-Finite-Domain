import Holant.SixBend

/-! Equal labels permit an exchange of just the shared index. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


abbrev Arms (a b : Fin n → ℕ) := Σ i, Fin (a i) × Fin (b i)
abbrev arm (i : Fin n) (x : Fin (a i)) (y : Fin (b i)) : Arms a b := ⟨i,x,y⟩

def leg (b : Fin n → ℕ) (i : Fin n) (x y : Fin (a i)) : Op (Arms a b) :=
  ∑ z : Fin (b i), Matrix.single (arm i x z) (arm i y z) 1

def crossing (a b : Fin n → ℕ) : Op (Arms a b × Arms a b) :=
  ∑ i, ∑ x : Fin (a i), ∑ y : Fin (a i), (b i : ℂ)⁻¹ •
    (leg b i x y ⊗ₖ leg b i y x)

def joined (K : Op (Arms a b)) :=
  crossing a b * (K ⊗ₖ K) * crossing a b

def Rectangular (K : Op (Arms a b)) : Prop :=
  (∀ i j, i ≠ j → ∀ x y z w, K (arm i x y) (arm j z w) = 0) ∧
  ∀ i, ∃ (U : Op (Fin (a i))) (V : Op (Fin (b i))),
    ∀ x y z w, K (arm i x y) (arm i z w) = U x z * V y w


theorem leg_star (i : Fin n) (x y : Fin (a i)) :
    (leg b i x y)ᴴ = leg b i y x := by
  simp [leg,Matrix.conjTranspose_sum]

theorem crossing_star (a b : Fin n → ℕ) : (crossing a b)ᴴ = crossing a b := by
  simp only [crossing,Matrix.conjTranspose_sum,conjTranspose_smul,star_inv₀,
    star_natCast,conjTranspose_kronecker,leg_star]
  exact sum_congr rfl fun _ _ => sum_comm

theorem leg_row (i : Fin n) (x y z : Fin (a i)) (w : Fin (b i)) (p : Arms a b) :
    leg b i x y (arm i z w) p = if x = z then (if arm i y w = p then 1 else 0) else 0 := by
  by_cases hx : x = z
  · subst z
    simp [leg,Matrix.sum_apply,Matrix.single_apply,ite_and,arm,eq_comm]
  simp [leg,Matrix.sum_apply,arm,hx]

theorem leg_off (i j : Fin n) (hij : i ≠ j) (x y : Fin (a i)) (z : Fin (a j))
    (w : Fin (b j)) (p : Arms a b) :
    leg b i x y (arm j z w) p = 0 := by
  have hn (d : Fin (b i)) : (arm i x d : Arms a b) ≠ arm j z w :=
    fun h => hij (congrArg Sigma.fst h)
  simp only [leg,Matrix.sum_apply,Matrix.single_apply,hn, false_and, ite_false,sum_const_zero]

theorem crossing_off (i j : Fin n) (hij : i ≠ j) (x : Fin (a i)) (y : Fin (b i))
    (z : Fin (a j)) (w : Fin (b j)) (p : Arms a b × Arms a b) :
    crossing a b (arm i x y,arm j z w) p = 0 := by
  simp only [crossing,Matrix.sum_apply,Matrix.smul_apply]
  apply sum_eq_zero
  intro k _
  by_cases hk : k = i
  · subst k; simp [leg_off i j hij]
  simp [leg_off k i hk]

theorem crossing_row (i : Fin n) (x z : Fin (a i)) (y w : Fin (b i))
    (p : Arms a b × Arms a b) :
    crossing a b (arm i x y,arm i z w) p =
      if (arm i z y,arm i x w) = p then (b i : ℂ)⁻¹ else 0 := by
  simp only [crossing,Matrix.sum_apply,Matrix.smul_apply]
  rw [sum_eq_single i]
  · rw [sum_eq_single x]
    · rw [sum_eq_single z]
      · simp [leg_row,Prod.ext_iff,ite_and,mul_ite]
        split_ifs <;> rfl
      · intro c _ hc; simp [leg_row,hc]
      · simp
    · intro c _ hc; simp [leg_row,hc]
    · simp
  · intro k _ hk
    simp [leg_off k i hk]
  · simp

end Holant.Six
