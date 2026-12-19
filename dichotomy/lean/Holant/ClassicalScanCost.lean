import Holant.ClassicalScanReverse

/-!
# A linear bound on the number of successful local scans

The incidence contribution puts label growth first and tensor-factor
cost second. The two ends of each edge have equal contributions.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {t : N.Sources}

def Profile.cost (U : N.Profile p) :=
  (Fintype.card (B p) - Fintype.card U.J) * (Fintype.card (B p)^3 + 1) + U.L.cost

def scanLimit (d : ℕ) := d * (d^3 + 1) + d^3

theorem Profile.slot_limit (U : N.Profile p) : U.L.cost ≤ Fintype.card (B p)^3 := by
  let d := Fintype.card (B p)
  have hi (j : U.J) : (∑ i, (Fintype.card (U.L.T j i) - 1)) ≤ d*d := by
    calc
      _ ≤ ∑ _ : U.L.I, d :=
        Finset.sum_le_sum fun i _ => (Nat.sub_le _ _).trans (Grid.slot_le U.L j i)
      _ = Fintype.card U.L.I * d := by simp
      _ ≤ d*d := Nat.mul_le_mul_right _ U.capacity
  calc
    _ ≤ ∑ _ : U.J, d*d := Finset.sum_le_sum fun j _ => hi j
    _ = Fintype.card U.J * (d*d) := by simp
    _ ≤ d*(d*d) := Nat.mul_le_mul_right _ U.size
    _ = Fintype.card (B p)^3 := by change d*(d*d) = d^3; ring

theorem Profile.cost_le (U : N.Profile p) {d : ℕ} (hd : Fintype.card (B p) ≤ d) :
    U.cost ≤ scanLimit d := by
  unfold Profile.cost scanLimit
  have h := Nat.pow_le_pow_left hd 3
  exact Nat.add_le_add (Nat.mul_le_mul ((Nat.sub_le _ _).trans hd)
    (Nat.add_le_add_right h 1)) (U.slot_limit.trans h)

theorem Profile.cost_lt {U W : N.Profile p}
    (h : Fintype.card W.J < Fintype.card U.J ∨
      Fintype.card W.J = Fintype.card U.J ∧ U.L.cost < W.L.cost) : U.cost < W.cost := by
  unfold Profile.cost
  rcases h with h|⟨e,h⟩
  · have hu := U.size
    have hm : Fintype.card (B p) - Fintype.card U.J + 1 ≤
        Fintype.card (B p) - Fintype.card W.J := by omega
    have he := Nat.mul_le_mul_right (Fintype.card (B p)^3 + 1) hm
    rw [Nat.add_mul,one_mul] at he
    have hb := U.slot_limit
    omega
  rw [e]
  exact Nat.add_lt_add_left h _

theorem Profile.cost_reverse (U : N.Profile t.val) : (U.reverse (t := t)).cost = U.cost := by
  unfold cost
  rw [← Fintype.card_congr (N.e t.val)]
  rfl

namespace Selection

def cost (W : N.Selection) := ∑ p, (W.item p).cost

theorem cost_le (W : N.Selection) {d : ℕ} (hd : ∀ p, Fintype.card (B p) ≤ d) :
    W.cost ≤ Fintype.card (Σ v, I v) * scanLimit d := by
  have h : W.cost ≤ ∑ _ : Σ v, I v, scanLimit d :=
    Finset.sum_le_sum fun p _ => (W.item p).cost_le (hd p)
  simpa using h

theorem cost_dual (W : N.Selection) (p : Σ v, I v) : (W.item (N.σ p)).cost = (W.item p).cost := by
  obtain ⟨u,rfl⟩ := N.sides.surjective p
  cases u with
  | inl t =>
    change (W.item (N.σ t.val)).cost = _
    rw [W.dual,Profile.cost_reverse]
    rfl
  | inr t =>
    change (W.item (N.σ (N.σ t.val))).cost = (W.item (N.σ t.val)).cost
    rw [N.invol,W.dual,Profile.cost_reverse]

theorem cost_lt {W W' : N.Selection} (p : Σ v, I v)
    (hu : (W'.item p).cost < (W.item p).cost)
    (h : ∀ q, q ≠ p → q ≠ N.σ p → W'.item q = W.item q) : W'.cost < W.cost := by
  apply Finset.sum_lt_sum _ ⟨p,Finset.mem_univ p,hu⟩
  intro q _
  by_cases e : q = p
  · subst q; exact hu.le
  by_cases u : q = N.σ p
  · subst q; rw [W'.cost_dual,W.cost_dual]; exact hu.le
  rw [h q e u]

end Selection
end Sites

end Holant.Pauli

