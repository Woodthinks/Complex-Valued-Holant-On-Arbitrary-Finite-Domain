import Holant.ClassicalPeriodAction
import Holant.ClassicalRoutePairing

/-!
# All returns on the same block agree after a fixed power

A conjugation and a trace map have nonzero pairing. The physical
comparison test therefore forces equality whenever these two forms
meet, even on a block of rank one.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : Op X} {A B E F : Map X X}


theorem Both.forgotten (H : Physical S) (hp : Pᴴ = P)
    {M N : Op X} (h : Step P P M A True) (g : Step P P N B False)
    (u : Both S U U A B) : A = B := by
  by_contra he
  have hn := u.separates H hp h g he
  obtain ⟨R,hr,hc⟩ := h.pure trivial
  rw [pairing,hc,backwards_conjugation,g.product not_false,
    Z_mul_C P P P R M ⟨hr.left,hr.right,hr.onQ,hr.onP⟩ h.start,trace_Z h.start] at hn
  exact one_ne_zero hn

theorem Both.same_power (H : Physical S) (hp : Pᴴ = P)
    {M N : Op X} {p q : Prop} (h : Step P P M A p) (g : Step P P N B q)
    (u : Both S U U A B) {n m : ℕ} (hn : 0 < n) (hn' : Fintype.card X ^ 4 ≤ n)
    (hd : n.factorial ∣ m) : A ^ m = B ^ m := by
  by_cases h₀ : p
  · have ha : Step P P M A True := (propext (iff_true_intro h₀)) ▸ h
    by_cases h₁ : q
    · have hb : Step P P N B True := (propext (iff_true_intro h₁)) ▸ g
      obtain ⟨k,rfl⟩ := hd
      rw [pow_mul,pow_mul,u.common_power H ⟨_,ha⟩ ⟨_,hb⟩ hn hn']
    have hb : Step P P N B False := (propext (iff_false_intro h₁)) ▸ g
    rw [u.forgotten H hp ha hb]
  have ha : Step P P M A False := (propext (iff_false_intro h₀)) ▸ h
  by_cases h₁ : q
  · have hb : Step P P N B True := (propext (iff_true_intro h₁)) ▸ g
    rw [u.exchange.forgotten H hp hb ha]
  rw [h.product h₀,g.product h₁]

omit [DecidableEq X] in
theorem off_diagonal {P Q M : Op X} {p : Prop} (h : Step P Q M A p)
    (he : Q * P = 0) : A * A = 0 := by
  calc
    _ = (A * Y Q) * (Y P * A) := by rw [last_anchor h,h.anchor]
    _ = 0 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (Y _),anchor_orth he,
        Matrix.zero_mul,Matrix.mul_zero]

theorem vanishes {P Q M : Op X} {p : Prop} (h : Step P Q M A p)
    (he : Q * P = 0) {n : ℕ} (hn : 2 ≤ n) : A ^ n = 0 := by
  rw [show n = 2+(n-2) by omega,pow_add,sq,off_diagonal h he,Matrix.zero_mul]

end Route

end Holant.Pauli

