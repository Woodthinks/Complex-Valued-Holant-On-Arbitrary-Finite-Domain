import Framework.BipartiteMatching

/-! Place a block of p-ended dummy vertices opposite every input. Each block balances the full lifted arity of that input. The original data matching then forces balance of the remaining slots. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open OddLift

variable {I V E : Type} {r : I → ℕ} {l : V → I} (p : ℕ)

def blanks (r : I → ℕ) (i : Option I) := pad p (degree r i)
def copies (n : ℕ) := (n+pad p n)/p
abbrev Dummies (r : I → ℕ) (l : V → I) := Σ v, Fin (copies p (r (l v)))
abbrev expanded (r : I → ℕ) (l : V → I) := extra (Dummies p r l) l
def sides (r : I → ℕ) (l : V → I) (s : V → Bool) : V ⊕ Dummies p r l → Bool :=
  Sum.elim s (fun j => !(s j.1))

theorem grouped (a : 0<p) (n : ℕ) (b : Bool) :
    ((copies p n : ℕ) : ℤ) * ((pad p 0 : ℤ) * sign (!b)) =
      -(((n : ℤ) + pad p n)* sign b) := by
  rw [dummy a,← mul_assoc,← Nat.cast_mul,copies,Nat.div_mul_cancel (divides a n),opposite,
      Nat.cast_add,mul_neg]

variable [Fintype V]
theorem filled (a : 0<p) (s : V → Bool) :
    excess (degree r + blanks p r) (expanded p r l) (sides p r l s)=0 := by
  rw [excess,Fintype.sum_sum_type]
  change (∑ v, ((r (l v) + pad p (r (l v)) : ℕ) : ℤ)*sign (s v))+
    (∑ j : Dummies p r l, ((0+pad p 0 : ℕ) : ℤ)*sign (!(s j.1)))=0
  simp only [zero_add,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,grouped p a,Nat.cast_add,Finset.sum_neg_distrib,add_neg_cancel]

theorem fill_aux [Fintype E] (a : 0<p) {w : Layout r l E} {s : V → Bool} (h : Colored w s) :
    excess (blanks p r) (expanded p r l) (sides p r l s)=0 := by
  have k : excess (degree r) (expanded p r l) (sides p r l s)=0 :=
    balanced (remains (Dummies p r l) w h _)
  have t := filled (r := r) (l := l) p a s
  simp only [excess,Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib] at t k
  rwa [k,zero_add] at t

theorem dummy_count [Fintype E] (w : Layout r l E) :
    Fintype.card (Dummies p r l) ≤ 2*Fintype.card E+2*p*Fintype.card V := by
  rw [← count w]
  simp only [Dummies,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ ≤ ∑ v, (r (l v)+2*p) := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact (Nat.div_le_self _ _).trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
    _ = _ := by rw [Finset.sum_add_distrib];simp [mul_comm]

end Holant.Framework.Plans
