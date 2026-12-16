import Holant.MachineCentered

/-!
# Exact weighted sums of moments

The coefficient of degree n in the product of a product of n linear factors and
a reversed moment vector gives the required linear combination. We use
one packed evaluation, with a uniform bit bound for each coordinate of
the product. Subsets appear only in the proof of this identity. No subset
enumeration occurs in the compiled algorithm.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Moments

variable {A : Type} [CommRing A] {n d : ℕ}

def degree (s : Fin n → Bool) : ℕ := ∑ i, if s i then 1 else 0

theorem degree_le (s : Fin n → Bool) : degree s ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun _ _ => by split <;> simp)
    _ = n := by simp

def index (s : Fin n → Bool) : Fin (n+1) := ⟨degree s,Nat.lt_succ_of_le (degree_le s)⟩

def summand (r : Fin n → A × A) (s : Fin n → Bool) := ∏ i, if s i then (r i).1 else (r i).2

def poly (r : Fin n → A × A) (x : A) := ∏ i, (x * (r i).1 + (r i).2)

theorem expand (r : Fin n → A × A) (x : A) :
    poly r x = ∑ s, x^(degree s) * summand r s := by
  let part := fun i (b : Bool) => if b then x * (r i).1 else (r i).2
  have h : poly r x = ∏ i, ∑ b : Bool, part i b := by
    simp [poly,part]
  rw [h,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [degree,summand,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> simp [part]

def transform (r : Fin n → A × A) (v : Fin (n+1) → A) := ∑ s, summand r s * v (index s)

theorem transform_moments {J : Type} [Fintype J] (r : Fin n → A × A) (q w : J → A) :
    transform r (fun k => ∑ j, w j * (q j)^k.val) = ∑ j, w j * poly r (q j) := by
  simp only [transform,Finset.mul_sum,expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  unfold index
  dsimp only
  ring

abbrev Pairs (n : ℕ) := (Fin n → Bool) × Fin (n+1)

def exp (j : Pairs n) := degree j.1 + (n - j.2.val)

def term (r : Fin n → A × A) (v : Fin (n+1) → A) (j : Pairs n) := summand r j.1 * v j.2

def packed (r : Fin n → A × A) (v : Fin (n+1) → A) (R : ℕ) :=
  poly r (R : A) * ∑ k : Fin (n+1), (R : A)^(n-k.val) * v k

theorem packed_sum (r : Fin n → A × A) (v : Fin (n+1) → A) (R : ℕ) :
    packed r v R = ∑ j, R^(exp j) • term r v j := by
  rw [packed,expand,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro k _
  simp only [nsmul_eq_mul,Nat.cast_pow,exp,term]
  rw [pow_add]
  ring

theorem middle (r : Fin n → A × A) (v : Fin (n+1) → A) :
    (∑ j, if exp j = n then term r v j else 0) = transform r v := by
  rw [Fintype.sum_prod_type,transform]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single_of_mem (index s) (Finset.mem_univ _)]
  · have h : exp (s,index s) = n := Nat.add_sub_of_le (degree_le s)
    rw [ite_eq_left h]
    rfl
  · intro k _ hk
    apply ite_eq_right
    intro h
    apply hk
    apply Fin.ext
    change k.val = degree s
    change degree s + (n-k.val) = n at h
    omega

def limit (B : Frame d A) (n u w : ℕ) :=
  2^n * (n+1) * 2^(width B 1 + n*(u + (scale B).bits.length) + w + (scale B).bits.length)

theorem total_bound (B : Frame d A) {u w : ℕ} (r : Fin n → A × A) (v : Fin (n+1) → A)
    (h1 : ∀ i, width B (r i).1 ≤ u) (hr : ∀ i, width B (r i).2 ≤ u)
    (hv : ∀ j, width B (v j) ≤ w) (i : Fin d) :
    ∑ j, |B.repr (term r v j) i| ≤ (limit B n u w : ℤ) := by
  let k := width B 1 + n*(u + (scale B).bits.length) + w + (scale B).bits.length
  have aux (j : Pairs n) : width B (term r v j) ≤ k := by
    apply (width_mul _ _ _).trans
    have g : width B (summand r j.1) ≤ width B 1 + n*(u + (scale B).bits.length) := by
      apply width_prod
      intro p
      split
      · exact h1 _
      · exact hr _
    exact Nat.add_le_add_right (Nat.add_le_add g (hv _)) _
  calc
    _ ≤ ∑ _ : Pairs n, ((2^k : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      have l := (coeff_bound B (term r v j) i).trans (Binary.bound _ k (aux j)).le
      simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr l
    _ = _ := by
      simp [Pairs,Fintype.card_prod,limit,k]

theorem recover (B : Frame d A) {u w : ℕ} (r : Fin n → A × A) (v : Fin (n+1) → A)
    (h1 : ∀ i, width B (r i).1 ≤ u) (hr : ∀ i, width B (r i).2 ≤ u)
    (hv : ∀ j, width B (v j) ≤ w) (i : Fin d) :
    Centered.read (limit B n u w) n
      (B.repr (packed r v (Centered.base (limit B n u w))) i) =
      B.repr (transform r v) i := by
  rw [packed_sum,← middle]
  simp only [map_sum,Finsupp.finsetSum_apply,map_nsmul,Finsupp.smul_apply]
  simp only [nsmul_eq_mul,Nat.cast_pow]
  refine (Centered.coefficients _ _ exp (fun j => B.repr (term r v j) i)
    (total_bound B r v h1 hr hv i)).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

end Holant.Oracle.Moments
