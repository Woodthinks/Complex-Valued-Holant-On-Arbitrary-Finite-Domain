import Holant.ChannelClassical
import Holant.Regular

/-!
# Classical transitions in a directed cone

For a candidate complex transfer B, test invertibility of its first d+1
entrywise powers. If columns overlap, one of the corresponding Gram
entries survives cancellation. Its absolute square gives a positive
definite nonnegative transfer with the prescribed transition.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]


/-- The operations on a classical wire needed below. -/
structure Supply (I : Type) [Fintype I] [DecidableEq I] where
  gates : Set (Op I)
  one : (1 : Op I) ∈ gates
  mul : ∀ {A B : Op I}, A ∈ gates → B ∈ gates → A * B ∈ gates
  adj : ∀ {A : Op I}, A ∈ gates → Aᴴ ∈ gates
  trans : ∀ {A : Op I}, A ∈ gates → Aᵀ ∈ gates
  copy : ∀ {A B : Op I}, A ∈ gates → B ∈ gates → A ⊙ B ∈ gates

variable {S : Supply I} {A B : Op I}

def Good (S : Supply I) (A : Op I) : Prop :=
  A ∈ S.gates ∧ A.PosDef ∧ ∀ i j, 0 ≤ A i j

def Rel (S : Supply I) (i j : I) : Prop :=
  ∃ A, Good S A ∧ A i j ≠ 0

omit [DecidableEq I] in
/-- A finite bound for detecting a nonempty multiset of nonzero numbers. -/
theorem power_detect (x : I → ℂ) (i : I) (hi : x i ≠ 0) :
    ∃ k : Fin (Fintype.card I + 1), ∑ j, x j ^ (k.val + 1) ≠ 0 := by
  classical
  by_contra! h
  have van (s : Finset ℂ) (k : ℕ) (hk : k + s.card ≤ Fintype.card I) :
      (∑ j, x j ^ (k + 1) * ∏ b ∈ s, (x j - b)) = 0 := by
    induction s using Finset.induction_on generalizing k with
    | empty =>
      simp only [Finset.card_empty,Nat.add_zero] at hk
      simpa using h ⟨k,Nat.lt_succ_of_le hk⟩
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hk
      have aux (z : ℂ) : z ^ (k+1) * ∏ b ∈ insert a s, (z - b) =
          z ^ (k+1+1) * ∏ b ∈ s, (z - b) - a * (z ^ (k+1) * ∏ b ∈ s, (z - b)) := by
        rw [Finset.prod_insert ha,pow_succ _ (k+1)]
        ring
      simp only [aux, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ih (k+1) (by omega), ih k (by omega),mul_zero,sub_zero]
  let s := (Finset.univ.image x).erase (x i)
  let f := fun z : ℂ => z * ∏ b ∈ s, (z - b)
  have hf : f (x i) ≠ 0 := mul_ne_zero hi (Finset.prod_ne_zero_iff.mpr fun b hb =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
  have hs : 0 + s.card ≤ Fintype.card I := by
    rw [Nat.zero_add]
    exact (Finset.card_erase_le ..).trans (Finset.card_image_le.trans_eq (Finset.card_univ))
  have he : (∑ j, f (x j)) = 0 := by simpa only [f,Nat.zero_add,pow_one] using van s 0 hs
  have hv : ∑ j, f (x j) = ((Finset.univ.filter fun j => x j = x i).card : ℂ) * f (x i) := by
    calc
      _ = ∑ j, if x j = x i then f (x i) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : x j = x i
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hx : x j ∈ s := Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          unfold f
          rw [Finset.prod_eq_zero hx (sub_self _), mul_zero]
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hv] at he
  have hc : (Finset.univ.filter fun j => x j = x i).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc) hf he

def power (A : Op I) (n : ℕ) : Op I := Matrix.of fun i j => A i j ^ (n+1)

theorem power_mem (h : A ∈ S.gates) (n : ℕ) : power A n ∈ S.gates := by
  induction n with
  | zero =>
    have he : power A 0 = A := by ext; simp [power]
    rw [he]; exact h
  | succ n ih =>
    have he : power A (n+1) = power A n ⊙ A := by ext; simp [power,pow_succ]
    rw [he]
    exact S.copy ih h

def test (A : Op I) : ℂ :=
  (∏ i, A i i) * ∏ k : Fin (Fintype.card I + 1), (power A k.val).det

theorem regular_test {f : (X → ℂ) → Op I} (h : ∀ i j, Regular fun x => f x i j) :
    Regular (fun x => test (f x)) :=
  (Regular.prod (fun i => h i i)).mul (Regular.prod fun k : Fin (Fintype.card I + 1) =>
    Regular.det (A := fun x => power (f x) k.val) fun i j => (h i j).pow (k.val+1))

theorem test_diag (hd : ∀ i j, i ≠ j → A i j = 0) (hi : ∀ i, A i i ≠ 0) :
    test A ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hi i) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  have he : power A k.val = diagonal (fun i => A i i ^ (k.val+1)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [power]
    · simp [power,hij,hd i j hij]
  rw [he,det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hi i)

theorem gram_good (h : A ∈ S.gates) (hu : IsUnit A) :
    Good S ((Aᴴ * A) ⊙ (Aᴴ * A)ᵀ) := by
  have hp := (posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr (hu.star.mul hu)
  refine ⟨S.copy (S.mul (S.adj h) h) (S.trans (S.mul (S.adj h) h)),
    hp.hadamard hp.transpose,fun i j => ?_⟩
  change 0 ≤ (Aᴴ * A) i j * (Aᴴ * A) j i
  rw [← hp.isHermitian.apply i j]
  exact star_mul_self_nonneg _

theorem rel_of_test {i j : I} (h : A ∈ S.gates) (ht : test A ≠ 0) (hne : A i j ≠ 0) :
    Rel S i j := by
  obtain ⟨hd, hp⟩ := mul_ne_zero_iff.mp ht
  have hii := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)
  obtain ⟨k,hk⟩ := power_detect (fun r => star (A r i) * A r j) i
    (mul_ne_zero (star_ne_zero.mpr hii) hne)
  let B := power A k.val
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hp k (Finset.mem_univ _)))
  refine ⟨_,gram_good (power_mem h k.val) hu,?_⟩
  have hab : (Bᴴ * B) i j ≠ 0 := by
    simpa only [B,power,mul_apply,conjTranspose_apply,of_apply,star_pow,mul_pow] using hk
  change (Bᴴ * B) i j * (Bᴴ * B) j i ≠ 0
  rw [← (isHermitian_conjTranspose_mul_self B).apply j i]
  exact mul_ne_zero hab (star_ne_zero.mpr hab)

/-- A nonnegative invertible return with positive diagonal carries each
of its transitions to a positive definite representative. -/
theorem retain {i j : I} (h : A ∈ S.gates) (hu : IsUnit A) (hn : ∀ i j, 0 ≤ A i j)
    (hd : 0 < A i i) (hne : A i j ≠ 0) : Rel S i j := by
  refine ⟨_,gram_good h hu,?_⟩
  have hg : (Aᴴ * A) i j ≠ 0 := by
    rw [mul_apply]
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => show 0 ≤ Aᴴ i k * A k j from
        mul_nonneg (star_nonneg_iff.mpr (hn k i)) (hn k j))).mp he i (Finset.mem_univ _)
    exact mul_ne_zero (star_ne_zero.mpr hd.ne') hne hz
  change (Aᴴ * A) i j * (Aᴴ * A) j i ≠ 0
  rw [← (isHermitian_conjTranspose_mul_self A).apply j i]
  exact mul_ne_zero hg (star_ne_zero.mpr hg)

omit [DecidableEq I] in
private theorem prod_nonzero {i j k : I} (hu : ∀ a b, 0 ≤ A a b)
    (hv : ∀ a b, 0 ≤ B a b) (h₁ : A i k ≠ 0) (h₂ : B k j ≠ 0) : (A * B) i j ≠ 0 := by
  rw [mul_apply]
  intro he
  exact mul_ne_zero h₁ h₂ ((Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => mul_nonneg (hu i r) (hv r j))).mp he k (Finset.mem_univ _))

/-- Concatenations retain all prescribed two-step paths. -/
theorem combine (ha : Good S A) (hb : Good S B) :
    ∃ W, Good S W ∧ ∀ i j k, A i k ≠ 0 → B k j ≠ 0 → W i j ≠ 0 := by
  let M := A * B
  have hf := S.mul ha.1 hb.1
  have hu := ha.2.1.isUnit.mul hb.2.1.isUnit
  have hn : ∀ i j, 0 ≤ M i j := by
    intro i j
    rw [show M = A * B from rfl, mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha.2.2 i k) (hb.2.2 k j)
  refine ⟨_,gram_good hf hu,fun i j k hak hbk => ?_⟩
  have h₁ : M i i ≠ 0 := prod_nonzero ha.2.2 hb.2.2 ha.2.1.diag_pos.ne' hb.2.1.diag_pos.ne'
  have h₂ : M i j ≠ 0 := prod_nonzero ha.2.2 hb.2.2 hak hbk
  have hg : (Mᴴ * M) i j ≠ 0 := prod_nonzero (A := Mᴴ)
    (fun a b => star_nonneg_iff.mpr (hn b a)) hn (star_ne_zero.mpr h₁) h₂
  change (Mᴴ * M) i j * (Mᴴ * M) j i ≠ 0
  rw [← (isHermitian_conjTranspose_mul_self M).apply j i]
  exact mul_ne_zero hg (star_ne_zero.mpr hg)

theorem identity_good (S : Supply I) : Good S 1 := by
  refine ⟨S.one,PosDef.one,fun i j => ?_⟩
  by_cases he : i = j <;> simp [one_apply,he]

theorem equiv (S : Supply I) : Equivalence (Rel S) where
  refl i := ⟨_,identity_good S,by simp⟩
  symm := by
    rintro i j ⟨A,ha,h⟩
    refine ⟨A,ha,?_⟩
    rw [← ha.2.1.isHermitian.apply]
    exact star_ne_zero.mpr h
  trans := by
    rintro i j k ⟨A,ha,h⟩ ⟨B,hb,h'⟩
    obtain ⟨W,hw,he⟩ := combine ha hb
    exact ⟨W,hw,he i k j h h'⟩

/-- A single transfer realizes the entire equivalence relation. -/
theorem saturate (S : Supply I) :
    ∃ W, Good S W ∧ ∀ i j, W i j ≠ 0 ↔ Rel S i j := by
  classical
  suffices aux : ∀ s : Finset (I × I), ∃ W, Good S W ∧
      ∀ p ∈ s, Rel S p.1 p.2 → W p.1 p.2 ≠ 0 by
    obtain ⟨W,hw,he⟩ := aux Finset.univ
    exact ⟨W,hw,fun i j => ⟨fun h => ⟨W,hw,h⟩,he (i,j) (Finset.mem_univ _)⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,identity_good S,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert p s _ ih =>
    obtain ⟨A,ha,he⟩ := ih
    by_cases h : Rel S p.1 p.2
    · obtain ⟨B,hb,hb'⟩ := h
      obtain ⟨W,hw,ht⟩ := combine ha hb
      refine ⟨W,hw,fun q hq hq' => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ht _ _ _ ha.2.1.diag_pos.ne' hb'
      · exact ht _ _ _ (he _ hq hq') hb.2.1.diag_pos.ne'
    · refine ⟨A,ha,fun q hq hq' => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (h hq').elim
      · exact he _ hq hq'

/-- A nontrivial class has a strict interaction. Zeros in other classes
are allowed in this criterion. -/
theorem strict {i j : I} (ha : Good S A) (hij : i ≠ j) (hne : A i j ≠ 0) :
    StrictClassical (A.map Complex.re) := by
  have hn (a b : I) := Complex.nonneg_iff.mp (ha.2.2 a b)
  have hr (a b : I) : ((A a b).re : ℂ) = A a b := Complex.ext rfl (hn a b).2
  have hs (a b : I) : (A a b).re = (A b a).re := by
    rw [← ha.2.1.isHermitian.apply a b]
    rfl
  refine ⟨fun a b => (hn a b).1,hs,fun a => (Complex.pos_iff.mp ha.2.1.diag_pos).1,
    fun a b hab => ?_,i,j,hij,(Complex.pos_iff.mp (lt_of_le_of_ne (ha.2.2 _ _) hne.symm)).1⟩
  let e : Fin 2 → I := ![a,b]
  have he : Function.Injective e := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [e,Ne.symm hab]
  have hd := (ha.2.1.submatrix he).det_pos
  rw [det_fin_two] at hd
  change 0 < A a a * A b b - A a b * A b a at hd
  change (A a b).re ^ 2 < (A a a).re * (A b b).re
  rw [← hr a a,← hr b b,← hr a b,← hr b a,hs b a,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub] at hd
  rw [pow_two]
  exact sub_pos.mp (Complex.pos_iff.mp hd).1

end Holant.Channel.Register