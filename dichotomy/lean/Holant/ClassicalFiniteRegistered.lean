import Holant.ClassicalFiniteTensor

/-!
# Uniform finite forms of registered local tensors

Given a common frame for each retained slot, all registered parts are,
up to a scalar, drawn from a finite algebraic list. The construction
works for varying index types, arities and finite abelian groups.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge Change Quadratic
open scoped Classical

def registered (M : Menu) (d b : ℕ) : Menu :=
  ratios (M.products b) ((d+1)^b) (d^2 * d).factorial (Nat.factorial_pos _)

variable {I : Type} [Fintype I] [DecidableEq I] {X G : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (G i)]
  [∀ i, AddCommGroup (G i)] {T : ∀ i, Projective (X i) (G i)}
  {V : ∀ i, Rot (X i)} {c : ∀ i, G i → ℂ} {M : Menu} {d b : ℕ}

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
theorem config_bound (hd : ∀ i, Fintype.card (X i) ≤ d) (hb : Fintype.card I ≤ b) :
    Fintype.card (Config X) ≤ (d+1)^b := by
  change Fintype.card (∀ i, X i) ≤ _
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : I, (d+1) := Finset.prod_le_prod fun i _ => Nat.le_succ_of_le (hd i)
    _ = (d+1)^Fintype.card I := by simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos d) hb

theorem registered_quotient
    (h : ∀ i, (T i).Located M (V i) (c i))
    (hd : ∀ i, Fintype.card (X i) ≤ d) (hb : Fintype.card I ≤ b)
    {x y : Config X → ℂ} (hy : y ≠ 0)
    (ht : Oracle.Chart.Weyl.ProductTest (D := X) (fun i => (T i).lineProjector) x y)
    {a : Config X} (ha : (frame V *ᵥ x) a ≠ 0) (z : Config X) :
    (frame V *ᵥ x) z / (frame V *ᵥ x) a ∈ (registered M d b).values := by
  have g : y ᵥ* (frame V)ᴴ ≠ 0 := by
    intro e
    apply hy
    have w := congrArg (fun r => r ᵥ* frame V) e
    rwa [Matrix.vecMul_vecMul,frame_unit,Matrix.vecMul_one,Matrix.zero_vecMul] at w
  exact (orthogonal h).ratio (card T) (config_bound hd hb) (Nat.factorial_pos _)
    (joint_entries h hb) (order h hd) g (tested ht) ha z

theorem registered_form
    (h : ∀ i, (T i).Located M (V i) (c i))
    (hd : ∀ i, Fintype.card (X i) ≤ d) (hb : Fintype.card I ≤ b)
    {x y : Config X → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : Oracle.Chart.Weyl.ProductTest (D := X) (fun i => (T i).lineProjector) x y) :
    ∃ (u : ℂ) (f : Config X → ℂ), u ≠ 0 ∧ frame V *ᵥ x = u • f ∧
      ∀ z, f z ∈ (registered M d b).values := by
  have nz : frame V *ᵥ x ≠ 0 := by
    intro e
    apply hx
    have w := congrArg (fun r => (frame V)ᴴ *ᵥ r) e
    rwa [Matrix.mulVec_mulVec,frame_unit,Matrix.one_mulVec,Matrix.mulVec_zero] at w
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
  change (frame V *ᵥ x) a ≠ 0 at ha
  refine ⟨_,_,ha,?_,registered_quotient h hd hb hy ht ha⟩
  funext z
  exact (mul_div_cancel₀ _ ha).symm

end FiniteForm

end Holant.Pauli

