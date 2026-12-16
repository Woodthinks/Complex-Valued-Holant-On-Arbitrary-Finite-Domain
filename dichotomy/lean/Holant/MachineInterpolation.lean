import Holant.MachineDenominators

/-!
# Uniform interpolation over an embedded finite order

A list may contain repetitions, zero weights and the target itself.
For each entry u = a/b different from the target we use bX−a. For
each coincidence with the target we use the constant factor one.
The resulting polynomial is nonzero at the target and zero at every
other signal value. The final normalization is a single field quotient.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {A K : Type} [CommRing A] [Field K] {φ : A →+* K}

namespace Moments
variable {n : ℕ}

def mapped (φ : A →+* K) (r : Fin n → A × A) : Fin n → K × K :=
  fun i => (φ (r i).1,φ (r i).2)

theorem map_summand (φ : A →+* K) (r : Fin n → A × A) (s : Fin n → Bool) :
    φ (summand r s) = summand (mapped φ r) s := by
  rw [summand,summand,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> rfl

theorem map_transform (r : Fin n → A × A) (a : Fin (n+1) → A) (b : A)
    (v : Fin (n+1) → K) (h : ∀ k, φ (a k) = φ b * v k) :
    φ (transform r a) = φ b * transform (mapped φ r) v := by
  rw [transform,transform,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul,map_summand,h,mul_left_comm]

variable [DecidableEq K]

def factor (u z : K) (a b : A) : A × A := if u = z then (0,1) else (b,-a)

theorem isolate {J : Type} [Fintype J] (r : Fin n → A × A) (u w : J → K) (z : K)
    (e : ∀ j, u j ≠ z → poly (mapped φ r) (u j) = 0)
    (hz : poly (mapped φ r) z ≠ 0) :
    transform (mapped φ r) (fun k => ∑ j, w j * (u j)^k.val) / poly (mapped φ r) z =
      ∑ j, if u j = z then w j else 0 := by
  rw [transform_moments,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : u j = z
  · rw [ite_eq_left h,h,mul_div_cancel_right₀ _ hz]
  · rw [ite_eq_right h,e j h, mul_zero,zero_div]

theorem good (u z : K) (a b : A) (hb : φ b ≠ 0) (ha : φ a = φ b * u) :
    z * φ (factor u z a b).1 + φ (factor u z a b).2 ≠ 0 := by
  by_cases e : u = z
  · simp [factor,e]
  simp only [factor,ite_eq_right e,map_neg,ha]
  rw [mul_comm z,← sub_eq_add_neg,← mul_sub]
  exact mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm e))

theorem bad (u z : K) (a b : A) (e : u ≠ z) (ha : φ a = φ b * u) :
    u * φ (factor u z a b).1 + φ (factor u z a b).2 = 0 := by
  simp [factor,e,ha,mul_comm]

end Moments

variable {X : Type} {d : ℕ} {B : Frame d A} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {n : X → ℕ}
namespace Exact
open Moments

theorem transform (r : (x : X) → Fin (n x) → A × A) (v : (x : X) → Fin (n x+1) → K)
    (hn : Unary ε ok enc n)
    (h₁ : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).1))
    (h₂ : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).2))
    (h : Exact ε ok (atIndex enc (fun x => n x+1)) B φ (fun y => v y.1 y.2)) :
    Exact ε ok enc B φ (fun x => Moments.transform (mapped φ (r x)) (v x)) := by
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := clear (hn.add (.const _ 1)) h
  exact ⟨_,_,program r (fun x i => a ⟨x,i⟩) hn h₁ h₂ ha,hb,hb₀,
    fun x => map_transform _ _ _ _ (fun i => hab ⟨x,i⟩)⟩

theorem eval_poly (r : (x : X) → Fin (n x) → A × A) {z : X → K}
    (hn : Unary ε ok enc n)
    (h₁ : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).1))
    (h₂ : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).2))
    (hz : Exact ε ok enc B φ z) :
    Exact ε ok enc B φ (fun x => poly (mapped φ (r x)) (z x)) :=
  product (fun x i => z x * φ (r x i).1 + φ (r x i).2) hn
    (((hz.read Sigma.fst (.base _ n)).mul (image φ h₁)).add (image φ h₂))

variable [DecidableEq K]

theorem interpolate (inj : Function.Injective φ) (r : Range n → K)
    {J : X → Type} [∀ x, Fintype (J x)] (u w : (x : X) → J x → K) (z : X → K)
    (reach : ∀ x j, u x j ≠ z x → ∃ i, r ⟨x,i⟩ = u x j)
    (hn : Unary ε ok enc n) (hr : Exact ε ok (atIndex enc n) B φ r)
    (hz : Exact ε ok enc B φ z)
    (hm : Exact ε ok (atIndex enc (fun x => n x+1)) B φ
      (fun y => ∑ j, w y.1 j * (u y.1 j)^y.2.val)) :
    Exact ε ok enc B φ (fun x => ∑ j, if u x j = z x then w x j else 0) := by
  have test := hr.eq (hz.read Sigma.fst (.base _ n)) inj
  obtain ⟨a,b,ha,hb,hb₀,hab⟩ := hr
  let v := fun (x : X) (i : Fin (n x+1)) => ∑ j, w x j * (u x j)^i.val
  let p := fun (x : X) (i : Fin (n x)) => factor (r ⟨x,i⟩) (z x) (a ⟨x,i⟩) (b ⟨x,i⟩)
  have h₁ : Element ε ok (atIndex enc n) B (fun y => (p y.1 y.2).1) := by
    apply (test.element (.const _ _ 0) hb).cong
    intro y
    simp only [p,factor]
    split <;> rfl
  have h₂ : Element ε ok (atIndex enc n) B (fun y => (p y.1 y.2).2) := by
    apply (test.element (.const _ _ 1) ha.neg).cong
    intro y
    simp only [p,factor]
    split <;> rfl
  have nz (x) : poly (mapped φ (p x)) (z x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => good _ _ _ _ (hb₀ ⟨x,i⟩) (hab _))
  have vanish (x) (j : J x) (h : u x j ≠ z x) :
      poly (mapped φ (p x)) (u x j) = 0 := by
    obtain ⟨i,hi⟩ := reach x j h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← hi]
    exact bad _ _ _ _ (hi ▸ h) (hab ⟨x,i⟩)
  exact ((transform p v hn h₁ h₂ hm).div (eval_poly p hn h₁ h₂ hz) nz).cong
    (fun x => isolate _ _ _ _ (vanish x) (nz x))

end Exact
end Holant.Oracle
