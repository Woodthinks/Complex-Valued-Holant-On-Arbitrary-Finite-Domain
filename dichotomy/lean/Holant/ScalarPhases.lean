import Holant.ScalarQuotient
import Holant.ScalarPalette

/-! Local phase factors up to a bounded list of roots. Corrections are
phases of valuation zero individually, including in small residue
characteristic. The size parameters are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Local
open Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    (a : ∀ e, X → L e)

variable {B Ω : Type} [Fintype B] [Fintype Ω] {d : ℕ} {n : Option X → X → ℕ}
    {a : ∀ e,X → L e} (F : (double a).Cover (together n) B Ω)
variable {k : Type} [Field k] {v : Descent.Place k}

def Listed (M : Set ℂ) (a : ∀ e,X → L e) (f : X → Unit v) : Prop :=
  ∃ (c : Unit v) (u : ∀ e,L e → Unit v), ∀ x,
    (c.read * (∏ e, (u e (a e x)).read)) * (f x).read ∈ M

omit [∀ e,Fintype (L e)] in
theorem listed [Nonempty Ω] (h : Samples a d n) (f : X → Unit v)
    {m : ℕ} (hm : 0 < m) (u : ∀ z : Ω × E, L z.2 → ℂ) (κ : Option X → B → ℂ)
    {K : Set ℂ} (hκ : ∀ t b, κ t b ∈ K)
    (hc : ∀ t b, (F.cost (signed f) t b).read ^ m =
      (∏ z, u z (F.labels t b z)) * κ t b)
    {i j : ℕ} (hi : Fintype.card B ≤ i) (hj : Fintype.card Ω * m ≤ j) :
    Listed (Palette.residual K i j) a f := by
  obtain ⟨c,w,hw⟩ := absorb h f
  refine ⟨c,w,fun x => ?_⟩
  rw [hw]
  apply Palette.root (Nat.mul_pos Fintype.card_pos hm) hj
  rw [powered F h f m u κ hc x]
  exact ⟨_,Palette.prod hi (hκ _),_,Palette.prod hi (hκ _),rfl⟩

omit [∀ e,Fintype (L e)] in
theorem from_probe [Nonempty Ω] (h : Samples a d n) (f : X → Unit v)
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (u : ∀ z : Ω × E, L z.2 → ℂ)
    (κ Y : Option X → B → ℂ) {K : Set ℂ} (hκ : ∀ t b, κ t b ∈ K)
    (hn : ∀ t b, κ t b ≠ 0)
    (hv : ∀ t b, Y t b = (F.cost (signed f) t b).read ^ m * κ t b)
    (hc : ∀ t b, (Y t b) ^ r = ∏ z, u z (F.labels t b z))
    {i j R : ℕ} (hi : Fintype.card B ≤ i) (hj : Fintype.card Ω * (m*r) ≤ j)
    (hR : r ≤ R) :
    Listed (Palette.residual (Palette.products (Inv.inv '' K) R) i j) a f := by
  apply listed F h f (Nat.mul_pos hm hr) u (fun t b => (κ t b)⁻¹ ^ r) _ _ hi hj
  · intro t b
    have e : Fintype.card (Fin r) ≤ R := by simpa using hR
    simpa using Palette.prod (M := Inv.inv '' K) (f := fun _ : Fin r => (κ t b)⁻¹)
      e (fun _ => ⟨_,hκ t b,rfl⟩)
  intro t b
  rw [← hc,hv,pow_mul,← mul_pow, mul_assoc,mul_inv_cancel₀ (hn t b),mul_one]

end Holant.PhaseFlow.Local
