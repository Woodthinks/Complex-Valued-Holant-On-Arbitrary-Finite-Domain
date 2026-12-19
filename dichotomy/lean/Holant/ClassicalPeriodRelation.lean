import Holant.ClassicalRouteWidth

/-!
# Return lengths for rectangular relations

A common power of the transfer relation is idempotent. Full domain,
full range and rectangularity turn this power into an equivalence.
Every one-step move therefore has a bounded-length return.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Pauli

namespace Route

open scoped Classical

variable {J : Type} {R : ℕ → J → J → Prop}

structure Powers (R : ℕ → J → J → Prop) : Prop where
  zero : ∀ x, R 0 x x
  add : ∀ m n x z, R (m+n) x z ↔ ∃ y, R m x y ∧ R n y z
  forward : ∀ x, ∃ y, R 1 x y
  backward : ∀ y, ∃ x, R 1 x y
  rectangle : ∀ n, 0 < n → ∀ x y a b, R n x a → R n y a → R n y b → R n x b

namespace Powers

variable (h : Powers R)

include h

theorem full (n : ℕ) (x : J) : (∃ y, R n x y) ∧ ∃ y, R n y x := by
  induction n with
  | zero => exact ⟨⟨x,h.zero x⟩,⟨x,h.zero x⟩⟩
  | succ n ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    obtain ⟨y,hy⟩ := h.forward a
    obtain ⟨z,hz⟩ := h.backward b
    exact ⟨⟨y,(h.add n 1 x y).mpr ⟨a,ha,hy⟩⟩,⟨z,by
      rw [Nat.add_comm]
      exact (h.add 1 n z x).mpr ⟨b,hz,hb⟩⟩⟩

theorem stable {i j : ℕ} (he : R i = R j) (m : ℕ) : R (i+m) = R (j+m) := by
  funext x y
  exact propext (by rw [h.add,h.add,he])

theorem periodic {i p : ℕ} (he : R i = R (i+p)) (m : ℕ) : R i = R (i+p*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (by rw [show i+p*m+p = i+p+p*m by omega]; exact h.stable he _)

theorem duplicate [Fintype J] {n : ℕ} (hn : 2 ^ (Fintype.card J * Fintype.card J) ≤ n) :
    R (n.factorial + n.factorial) = R n.factorial := by
  have hu : ¬ Function.Injective (fun i : Fin (n+1) => R i) := by
    intro he
    have hc := Fintype.card_le_of_injective _ he
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fun,Fintype.card_prop,
      ← pow_mul] at hc
    omega
  unfold Function.Injective at hu
  push Not at hu
  obtain ⟨i,j,he,hne⟩ := hu
  obtain ⟨a,b,hab,hb,he⟩ : ∃ a b, a < b ∧ b ≤ n ∧ R a = R b := by
    rcases lt_or_gt_of_ne hne with hk|hk
    · exact ⟨i,j,hk,Nat.le_of_lt_succ j.isLt,he⟩
    exact ⟨j,i,hk,Nat.le_of_lt_succ i.isLt,he.symm⟩
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) ((Nat.sub_le _ _).trans hb)
  have hp : R a = R (a+(b-a)) := by rwa [Nat.add_sub_of_le hab.le]
  have hq := h.periodic hp m
  rw [← hm] at hq
  have ha : a ≤ n.factorial := (hab.le.trans hb).trans n.self_le_factorial
  simpa only [show a+n.factorial+(n.factorial-a) = n.factorial+n.factorial by omega,
    Nat.add_sub_of_le ha] using (h.stable hq (n.factorial-a)).symm

theorem equivalent {q : ℕ} (hq : 0 < q) (hh : R (q+q) = R q) : Equivalence (R q) := by
  have tr : ∀ {x y z}, R q x y → R q y z → R q x z := by
    intro a b c hab hbc
    have ht := (h.add q q a c).mpr ⟨b,hab,hbc⟩
    exact hh ▸ ht
  have ref (x : J) : R q x x := by
    obtain ⟨⟨b,hb⟩,⟨a,ha⟩⟩ := h.full q x
    exact h.rectangle q hq x a b x hb (tr ha hb) ha
  exact ⟨ref,fun {x y} hy => h.rectangle q hq y x y x (ref y) hy (ref x),fun h₁ h₂ => tr h₁ h₂⟩

theorem close {q : ℕ} (hq : 0 < q) (hh : R (q+q) = R q)
    {x y : J} (hxy : R 1 x y) : R (2*q-1) y x := by
  obtain ⟨z,hz⟩ := (h.full (q-1) x).2
  have hy : R q z y := by
    have he := (h.add (q-1) 1 z y).mpr ⟨x,hz,hxy⟩
    rwa [Nat.sub_add_cancel hq] at he
  have hx := (h.equivalent hq hh).symm hy
  rw [show 2*q-1 = q+(q-1) by omega]
  exact (h.add q _ y x).mpr ⟨z,hx,hz⟩

end Powers

end Route

end Holant.Pauli

