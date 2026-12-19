import Holant.ScalarLists

/-! The two graphs used for phase normalization have the same
incidence calculus.  The two functions on each edge may inspect
different coordinates of the same vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {V E : Type} {L : E → Type} {A : V → Type}
    [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]

structure Network (L : E → Type) (A : V → Type) where
  site : E → Bool → V
  label : ∀ e b, A (site e b) → L e

abbrev Row (V : Type) {E : Type} (L : E → Type) := V ⊕ (Σ e,L e)
abbrev Cell {V : Type} (A : V → Type) := Σ v,A v

namespace Network
variable (P : Network L A) {R : Type} [AddCommMonoid R]

def volume (n : Cell A → R) (v : V) := ∑ x, n ⟨v,x⟩

def mass (n : Cell A → R) (e : E) (b : Bool) (j : L e) :=
  ∑ x, if P.label e b x = j then n ⟨P.site e b,x⟩ else 0

def Balanced (p : Cell A → ℝ) : Prop :=
    (∀ x, 0 < p x) ∧ (∀ v, volume p v = 1) ∧
      ∀ e j, P.mass p e false j = P.mass p e true j

def matrix : Incidence (Cell A) (Row V L) where
  toFun n := Sum.elim (volume n)
    (fun z => P.mass n z.1 false z.2 - P.mass n z.1 true z.2)
  map_add' n m := by
    funext r
    rcases r with v | ⟨e,j⟩
    · simp [volume,sum_add_distrib]
    · simp only [Sum.elim_inr,Pi.add_apply,mass,ite_add_zero,sum_add_distrib]
      exact add_sub_add_comm _ _ _ _
  map_smul' a n := by
    funext r
    rcases r with v | ⟨e,j⟩
    · simp [volume,mul_sum]
    · simp [mass,mul_sub,mul_sum,mul_ite]

def Schedule (d : ℕ) (n : Cell A → ℕ) : Prop :=
  (∀ x, 0 < n x) ∧ (∀ v, volume n v = d) ∧
    ∀ e j, P.mass n e false j = P.mass n e true j

omit [Fintype E] [∀ e,Fintype (L e)] in
theorem positive {p : Cell A → ℝ} (h : P.Balanced p) :
    ∃ d, 0 < d ∧ ∃ n, P.Schedule d n := by
  obtain ⟨n,d,F,hn,hd,he,h1⟩ := counts h.1
  refine ⟨d,hd,n,hn,fun v => ?_,fun e j => ?_⟩
  · have b := congrArg F (h.2.1 v)
    simp only [volume,map_sum,he,h1] at b
    unfold volume
    exact_mod_cast b
  have hu (b : Bool) : F (P.mass p e b j) = (↑(P.mass n e b j : ℕ) : ℚ) := by
    simp only [mass,map_sum,apply_ite F,he,map_zero,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  exact Nat.cast_injective (R := ℚ)
    ((hu false).symm.trans ((congrArg F (h.2.2 e j)).trans (hu true)))

omit [Fintype E] [∀ e, Fintype (L e)] in
theorem tests {p : Cell A → ℝ} (h : P.Balanced p) :
    ∃ (d : ℕ) (n : Option (Cell A) → Cell A → ℕ), 0 < d ∧
      (∀ t, P.Schedule d (n t)) ∧
      ∀ x, Incidence.integral (n (some x)) - Incidence.integral (n none) =
        Incidence.relation P.matrix x := by
  obtain ⟨d,hd,m,hm⟩ := P.positive h
  obtain ⟨n,c,hc,hn,he,hr⟩ := Incidence.lists P.matrix hm.1
  refine ⟨c*d,n,Nat.mul_pos hc hd,fun t => ⟨hn t,fun v => ?_,fun e j => ?_⟩,hr⟩
  · have b := congrFun (he t) (Sum.inl v)
    have hv : (↑(volume (n t) v : ℕ) : ℤ) = (c:ℤ) * (↑(volume m v : ℕ) : ℤ) := by
      simpa [matrix,volume,Incidence.integral,nsmul_eq_mul] using b
    rw [hm.2.1] at hv
    exact_mod_cast hv
  have b := congrFun (he t) (Sum.inr ⟨e,j⟩)
  have hv : (↑(P.mass (n t) e false j : ℕ) : ℤ) - P.mass (n t) e true j =
      (c:ℤ) * ((↑(P.mass m e false j : ℕ) : ℤ) - P.mass m e true j) := by
    simpa [matrix,mass,Incidence.integral,nsmul_eq_mul,Nat.cast_ite] using b
  rw [hm.2.2,sub_self,mul_zero] at hv
  exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hv)

end Network
end Holant.PhaseFlow
