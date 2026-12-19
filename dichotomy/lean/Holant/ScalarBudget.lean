import Holant.ScalarVisible
import Holant.ScalarDetection

/-! A local schedule, the simultaneous nonvanishing refinement and
the two powering operations all have bounds in the local format. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.PhaseFlow.Local
open ClassicalSum Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    {r s d k : ℕ}

def baseSize (s k : ℕ) := k.factorial ^ (s+1)

def width (D : Type) [Fintype D] [DecidableEq D] (r s k : ℕ) :=
  Network.Bound D (baseSize s k * r) ((s+1)*k) * baseSize s k

theorem base_size (hx : Fintype.card X ≤ s) {m : ℕ} (hm : m ≤ k) :
    Fintype.card (Network.Sheets (Option X) (Fin m)) ≤ baseSize s k := by
  unfold Network.Sheets
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_perm,Fintype.card_fin]
  exact (Nat.pow_le_pow_left (Nat.factorial_le hm) _).trans
    (Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.add_le_add_right hx 1))

def points (d b : ℕ) := (d+1) ^ b

def powerCost (d b : ℕ) :=
  (1 + ∑ t ∈ range (points d b + 1), Scalar.cost t) ^ b

theorem points_bound (h : ∀ e,Fintype.card (L e) ≤ d) (he : Fintype.card E ≤ r) :
    Fintype.card (∀ e,L e) ≤ points d r := by
  rw [Fintype.card_pi]
  apply le_trans (prod_le_prod (g := fun _ => d+1) fun i _ => (h i).trans (Nat.le_succ _))
  rw [prod_const,card_univ]
  exact Nat.pow_le_pow_right (by omega) he

theorem power_bound {m n : ℕ} (hm : m ≤ points d r) (hn : n ≤ r) :
    Scalar.cost m ^ n ≤ powerCost d r := by
  have h := single_le_sum (f := Scalar.cost) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hm))
  exact (Nat.pow_le_pow_left (h.trans (Nat.le_add_left _ 1)) n).trans
    (Nat.pow_le_pow_right (by omega) hn)

def palette (M : Set ℂ) (r d k w : ℕ) :=
  let b := r*w
  let q := points d b
  let R := powerCost d b
  Palette.residual (Palette.products (Inv.inv '' (Palette.products M q)) R) k (w * (q * R))

theorem finite_palette {M : Set ℂ} (h : M.Finite) (r d k w : ℕ) :
    (palette M r d k w).Finite :=
  Palette.finite_residual (Palette.finite_products ((Palette.finite_products h _).image _) _) _ _

end Holant.PhaseFlow.Local
