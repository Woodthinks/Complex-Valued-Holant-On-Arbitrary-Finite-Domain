import Holant.MachineFrobenius
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Coordinates with a bounded Frobenius period

A uniform period for each coordinate gives a uniform period for a
finite tuple. The projections of this ring commute with polynomial
evaluation. No smoothness or separability condition on a chart is used.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Period
open Polynomial

variable {I J : Type} {Ω : I → Type} [∀ i, Field (Ω i)]
variable {R : Type} [Field R]

theorem multiple (f : R →+* R) {x : R} {m n : ℕ}
    (h : (f ^ m) x = x) (d : m ∣ n) : (f ^ n) x = x := by
  obtain ⟨k,rfl⟩ := d
  rw [pow_mul]
  induction k with
  | zero => rfl
  | succ k hk =>
    rw [pow_succ]
    change ((f ^ m) ^ k) ((f ^ m) x) = x
    rw [h]
    exact hk

variable (F : ∀ i, Ω i →+* Ω i)

def Fits (a : ∀ i, Ω i) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ i, (F i ^ n) (a i) = a i

def ring : Subring (∀ i, Ω i) where
  carrier := {a | Fits F a}
  zero_mem' := ⟨1,Nat.zero_lt_one,fun i => map_zero _⟩
  one_mem' := ⟨1,Nat.zero_lt_one,fun i => map_one _⟩
  add_mem' := by
    rintro a b ⟨m,hm,h⟩ ⟨n,hn,g⟩
    refine ⟨m*n,Nat.mul_pos hm hn,fun i => ?_⟩
    rw [Pi.add_apply,map_add,multiple _ (h i) (dvd_mul_right m n),
      multiple _ (g i) (dvd_mul_left n m)]
  mul_mem' := by
    rintro a b ⟨m,hm,h⟩ ⟨n,hn,g⟩
    refine ⟨m*n,Nat.mul_pos hm hn,fun i => ?_⟩
    rw [Pi.mul_apply,map_mul,multiple _ (h i) (dvd_mul_right m n),
      multiple _ (g i) (dvd_mul_left n m)]
  neg_mem' := by
    rintro a ⟨m,hm,h⟩
    exact ⟨m,hm,fun i => by rw [Pi.neg_apply,map_neg,h]⟩

def proj (i : I) : ring F →+* Ω i where
  toFun z := z.val i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem together (s : Finset J) (a : J → ring F) :
    ∃ n : ℕ, 0 < n ∧ ∀ j ∈ s, ∀ i, (F i ^ n) (proj F i (a j)) = proj F i (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Nat.zero_lt_one,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨m,hm,h⟩ := (a j).property
    obtain ⟨n,hn,g⟩ := ih
    refine ⟨m*n,Nat.mul_pos hm hn,fun t ht i => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact multiple _ (h i) (dvd_mul_right m n)
    · exact multiple _ (g t ht i) (dvd_mul_left n m)

theorem map_equal (p : (ring F)[X]) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, (p.map (proj F i)).map (F i ^ n) = p.map (proj F i) := by
  obtain ⟨n,hn,h⟩ := together F p.support p.coeff
  refine ⟨n,hn,fun i => ?_⟩
  ext j
  rw [coeff_map,coeff_map]
  by_cases hj : j ∈ p.support
  · exact h j hj i
  · rw [notMem_support_iff.mp hj,map_zero,map_zero]

theorem root_period (f : R →+* R) {m : ℕ} (p : R[X]) (h : p.map f = p)
    (hd : p.natDegree ≤ m) (z : R) (hz : z ∈ p.roots) : (f ^ m.factorial) z = z := by
  classical
  let s := p.roots.toFinset
  have hm (x : s) : f x.val ∈ s := by
    apply Multiset.mem_toFinset.mpr
    have g := Multiset.mem_toFinset.mp x.property
    rw [mem_roots'] at g ⊢
    refine ⟨g.1,?_⟩
    rw [IsRoot.def,← h,eval_map_apply,g.2.eq_zero,map_zero]
  let a : s → s := fun x => ⟨f x.val,hm x⟩
  have ha : Function.Injective a := fun _ _ he => Subtype.ext
    (f.injective (congrArg Subtype.val he))
  let e : Equiv.Perm s := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
  have hc : Fintype.card s ≤ m := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le p.roots).trans (p.card_roots'.trans hd)
  have dvd : Nat.card (Equiv.Perm s) ∣ m.factorial := by
    rw [Nat.card_perm,Nat.card_eq_fintype_card]
    exact Nat.factorial_dvd_factorial hc
  have he : e ^ m.factorial = 1 := by
    obtain ⟨k,hk⟩ := dvd
    rw [hk,pow_mul,pow_card_eq_one',one_pow]
  let x : s := ⟨z,Multiset.mem_toFinset.mpr hz⟩
  have comm : ∀ n : ℕ, (f ^ n) z = ((e ^ n) x).val := by
    intro n
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ',pow_succ']
      change f ((f ^ n) z) = f (((e ^ n) x).val)
      rw [hn]
  rw [comm,he]
  rfl

end Holant.Oracle.Period
