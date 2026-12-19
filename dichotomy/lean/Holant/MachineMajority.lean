import Holant.MachineSum
import Holant.MachineOrbitIndex

/-!
# Majority for binary integers

Count the equal entries above each position, then average over all
positions carrying a strict majority value. Every loop bound depends
only on the number of entries, not on their values.
-/

set_option autoImplicit false
namespace Holant.Oracle.Majority

variable {n : ℕ} (f : Fin n → ℕ) (k : ℕ)

def votes (i : Fin n) := (Finset.univ.filter (fun j => f j = f i)).card

def winner := (∑ i, if k < votes f i then f i else 0) /
  (∑ i, if k < votes f i then 1 else 0)

theorem recover (len : n = 2*k+1) (z : ℕ)
    (few : (Finset.univ.filter (fun j => f j ≠ z)).card ≤ k) : winner f k = z := by
  have more : k < (Finset.univ.filter (fun j => f j = z)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j => f j = z)
    rw [Finset.card_univ,Fintype.card_fin] at h
    change (Finset.univ.filter (fun j => f j = z)).card +
      (Finset.univ.filter (fun j => f j ≠ z)).card = n at h
    omega
  have e (i : Fin n) : k < votes f i ↔ f i = z := by
    constructor
    · intro h
      by_contra ne
      exact h.not_ge (le_trans (Finset.card_le_card
        (Finset.monotone_filter_right _ (q := fun j => f j ≠ z) (fun j _ (hj : f j = f i) => fun he => ne (hj.symm.trans he)))) few)
    · intro h
      rw [votes,h]
      exact more
  unfold winner
  simp only [e,← Finset.sum_filter]
  have eq := Finset.sum_congr (s₁ := Finset.univ.filter (fun j => f j = z))
    (f := f) (g := fun _ => z) rfl (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [eq,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one]
  exact Nat.mul_div_cancel_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) more)

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {r u : X → ℕ} {a : (x : X) → Fin (r x) → ℕ}

theorem program (hr : Unary ε ok enc r) (hu : Unary ε ok enc u)
    (ha : Binary ε ok (atIndex enc r) (fun y => a y.1 y.2)) :
    Binary ε ok enc (fun x => winner (a x) (u x)) := by
  let s := fun y : Range r => r y.1
  have j := Unary.index (ε := ε) (ok := ok) (atIndex enc r) s
  have i : Binary ε ok (atIndex (atIndex enc r) s) (fun y => a y.1.1 y.1.2) :=
    ha.read Sigma.fst (Builds.base _ _)
  have b : Binary ε ok (atIndex (atIndex enc r) s) (fun y => a y.1.1 y.2) :=
    ha.read (fun y : Range s => ⟨y.1.1,y.2⟩) (((Builds.base enc r).atBase s).field j)
  have v := Unary.count (fun y l => a y.1 l = a y.1 y.2) (hr.atBase r) (b.eq i)
  have p := (hu.atBase r).lt v
  exact (Binary.sum (fun x i => if u x < votes (a x) i then a x i else 0) hr
    (p.binary ha (.const _ 0))).div
    (Binary.sum (fun x i => if u x < votes (a x) i then 1 else 0) hr
      (p.binary (.const _ 1) (.const _ 0)))

end Holant.Oracle.Majority
