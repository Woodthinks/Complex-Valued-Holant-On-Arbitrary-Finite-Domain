import Holant.SixJoined

/-! At identical frames the two exchanges multiply to a weighted
equality of the classical labels. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


def markers (a b : Fin n → ℕ) : Matrix (Arms a b × Arms a b) (Fin n) ℂ :=
  Matrix.of fun p i => if p.1 = p.2 ∧ p.1.1 = i then (b i : ℂ)⁻¹ else 0

theorem at_one (a b : Fin n → ℕ) (x y u v : Arms a b) :
    joined (1 : Op (Arms a b)) (x,y) (u,v) =
      if x = u ∧ y = v ∧ x.1 = y.1 then ((b x.1 : ℂ)⁻¹)^2 else 0 := by
  change network (joined (1 : Op (Arms a b))) (x,u) (y,v) = _
  by_cases h : x.1 = y.1 ∧ u.1 = v.1
  · obtain ⟨i,x₁,y₁⟩ := x
    obtain ⟨j,z,w⟩ := y
    obtain ⟨k,u₁,v₁⟩ := u
    obtain ⟨l,s,t⟩ := v
    change i = j ∧ k = l at h
    obtain ⟨rfl,rfl⟩ := h
    rw [joined_entry]
    by_cases hi : i = k
    · subst k
      simp [Matrix.one_apply,arm,ite_and,mul_ite,ite_mul,sq]
      split_ifs <;> simp_all
    · have hh (x : Fin (a i)) (y : Fin (b i)) (u : Fin (a k)) (v : Fin (b k)) :
          (arm i x y : Arms a b) ≠ arm k u v := fun e => hi (congrArg Sigma.fst e)
      simp only [Matrix.one_apply,hh,ite_false,mul_zero,zero_mul,false_and]
  rw [joined_off _ _ _ _ _ (not_and_or.mp h)]
  split
  · next he => obtain ⟨rfl,rfl,hxy⟩ := he; exact (h ⟨hxy,hxy⟩).elim
  rfl

theorem at_one_rank (a b : Fin n → ℕ) :
    (network (joined (1 : Op (Arms a b)))).rank ≤ n := by
  have he : network (joined (1 : Op (Arms a b))) = markers a b * (markers a b)ᵀ := by
    ext ⟨x,u⟩ ⟨y,v⟩
    change joined (1 : Op (Arms a b)) (x,y) (u,v) = _
    rw [at_one,Matrix.mul_apply]
    by_cases hx : x = u
    · subst u
      simp [markers,ite_and,ite_mul,mul_ite,sq,eq_comm]
      split_ifs <;> simp_all
    simp [markers,hx]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq
    (Fintype.card_fin _))

end Holant.Six
