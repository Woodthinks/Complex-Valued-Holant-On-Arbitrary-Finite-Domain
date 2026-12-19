import Holant.TorusView

/-! The marginal is block diagonal whenever the other slots determine
the missing weight. The statement applies to every tilt of the ket. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus

theorem block_diagonal (g : Config K → ℂ) (i : I) (z : K i → ℝ)
    (h : ∀ x x' : Config K, g x ≠ 0 → g x' ≠ 0 →
      (∀ j, j ≠ i → x j = x' j) → z (x i) = z (x' i)) :
    Commute (Matrix.diagonal (fun a => (z a : ℂ))) (reduced g (one K i)) := by
  let A := one K i
  let B := view K (Other i)
  let x a y := (A.split B rfl).symm (a,y)
  have he (a b : K i) y (ha : g (x a y) ≠ 0) (hb : g (x b y) ≠ 0) : z a = z b := by
    obtain ⟨a₁,a₂⟩ := A.read_split B rfl a y
    obtain ⟨b₁,b₂⟩ := A.read_split B rfl b y
    have hz := h _ _ ha hb (fun j hj => (B.eq _ _).mp (a₂.trans b₂.symm) j (by simp [Other,hj]))
    change z (A.read (x a y)) = z (A.read (x b y)) at hz
    rwa [show A.read (x a y) = a from a₁, show A.read (x b y) = b from b₁] at hz
  rw [Commute,SemiconjBy]
  ext a b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,reduced_entry g _ B rfl,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  change (z a : ℂ) * (g (x a y) * star (g (x b y))) =
    g (x a y) * star (g (x b y)) * (z b : ℂ)
  by_cases ha : g (x a y) = 0
  · simp [ha]
  by_cases hb : g (x b y) = 0
  · simp [hb]
  rw [he a b y ha hb,mul_comm]

theorem rotated_blocks (Q : ∀ j, Rot (K j)) (g : Config K → ℂ) (i : I) (z : K i → ℝ)
    (h : ∀ x x' : Config K, turn Q g x ≠ 0 → turn Q g x' ≠ 0 →
      (∀ j, j ≠ i → x j = x' j) → z (x i) = z (x' i)) :
    Commute (realRotate (Q i) z) (reduced g (one K i)) := by
  have hb := block_diagonal (turn Q g) i z h
  have he := reduced_expand (fun j => (Q j).val) (fun j => rot_left (Q j)) (turn Q g) i
  rw [back] at he
  rw [he]
  change Commute (Channel.expand (Q i).val (Matrix.diagonal (fun a => (z a : ℂ)))) _
  rw [Commute,SemiconjBy,expand_mul (rot_left (Q i)),expand_mul (rot_left (Q i)),hb.eq]

end Torus
end Holant.Pauli.Change
