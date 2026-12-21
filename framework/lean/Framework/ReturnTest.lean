import Framework.Returns

/-! The periodicity test uses returns of the same matrix. It suffices to close the family under one prescribed power. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Returns.Coordinates
open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (B : Coordinates J I)

def periodic (A : Matrix J J ℂ) := ∀ i j, B.ret A i ≠ 0 → B.ret A j ≠ 0 →
    ∃ k : ℕ, 0<k ∧ (B.ret A i / B.ret A j)^k=1

omit [DecidableEq J] in
theorem of_identity (A : Matrix J J ℂ) {n : ℕ} (p : 0<n) (h : ∀ i j,
    B.ret A i * B.ret A j * (B.ret A i^n-B.ret A j^n)=0) : B.periodic A := by
  intro i j a b
  refine ⟨n,p,?_⟩
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ b)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h i j)).resolve_left (mul_ne_zero a b))

theorem at_power {A : Matrix J J ℂ} (h : B.monomial A)
    (k : B.periodic (A^(Fintype.card I).factorial)) : Spectral.Periodic A := by
  intro x a y b p q
  obtain ⟨i,r⟩ := B.returned h a p
  obtain ⟨j,s⟩ := B.returned h b q
  obtain ⟨n,f,g⟩ := k i j (r.symm ▸ pow_ne_zero _ p) (s.symm ▸ pow_ne_zero _ q)
  rw [r,s] at g
  exact ⟨_,Nat.mul_pos (Nat.factorial_pos _) f,by rw [pow_mul,div_pow]; exact g⟩

theorem test {S : Set (Matrix J J ℂ)} (h : ∀ A ∈ S, B.monomial A)
    (p : ∀ A ∈ S, A^(Fintype.card I).factorial ∈ S) :
    (∀ A ∈ S, Spectral.Periodic A) ↔ ∀ A ∈ S, B.periodic A := by
  exact ⟨fun f A e i j a b => f A e _ (B.root (h A e) a) _ (B.root (h A e) b) a b,
    fun g A e => B.at_power (h A e) (g _ (p A e))⟩

theorem zero {K : Type*} [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
    (M : Matrix J J K) {A : Matrix J J ℂ} (t : M.map (algebraMap K ℂ)=A)
    (h : B.monomial A) (p : B.periodic A) (i j : I) :
    B.ret A i * B.ret A j *
      (B.ret A i^Orders.exponent K (Fintype.card J)-B.ret A j^Orders.exponent K (Fintype.card J))=0 := by
  subst A
  by_cases a : B.ret (M.map (algebraMap K ℂ)) i=0
  · rw [a,zero_mul,zero_mul]
  by_cases b : B.ret (M.map (algebraMap K ℂ)) j=0
  · rw [b,mul_zero,zero_mul]
  have y := Orders.root_ratio_pow M (B.root h a) (B.root h b) (p i j a b)
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ b)] at y
  rw [y,sub_self,mul_zero]

end Holant.Framework.Returns.Coordinates
