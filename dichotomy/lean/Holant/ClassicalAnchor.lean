import Holant.ClassicalBlocks

/-!
# Locating a product vector in a matched support

Expand a product vector in the columns of the matched density. A live
coefficient forces every shared-index diagonal component in its block
to be nonzero. A second shared index would force a live off-diagonal
component, so the shared factor is a singleton. This also allows free
variation of the left spectator at a fixed right vector.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix
open scoped MatrixOrder ComplexOrder

variable {U Y : Type} [Fintype U] [Fintype Y]

namespace MatchedSpace

variable (M : Blocks U Y)

def scale (i : Fin M.n) (a : M.A i) (b : M.B i) (c : M.C i) :=
  M.p.coeff i * (M.beta i).coeff b * (M.theta i).coeff c * (M.eta i).coeff a

theorem scale_ne (i : Fin M.n) (a : M.A i) (b : M.B i) (c : M.C i) :
    scale M i a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (M.p.coeff_ne_zero i) ((M.beta i).coeff_ne_zero b))
    ((M.theta i).coeff_ne_zero c)) ((M.eta i).coeff_ne_zero a)

def row (z : M.BC → ℂ) (t : M.AB) (y : Y) :=
  ∑ c : M.C t.1, scale M t.1 t.2.1 t.2.2 c * z ⟨t.1,t.2.2,c⟩ *
    M.R.vec ⟨t.1,t.2.1,c⟩ y

theorem rearrange (z : M.BC → ℂ) (x : U) (y : Y) :
    (∑ s, M.kraus s x y * z s) = ∑ t, M.L.vec t x * row M z t y := by
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Blocks.kraus,Matrix.of_apply,row,
    scale,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ c : M.C i, ∑ a : M.A i, scale M i a b c * M.L.vec ⟨i,a,b⟩ x *
    M.R.vec ⟨i,a,c⟩ y * z ⟨i,b,c⟩) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  unfold scale
  ac_rfl

variable {v : U → ℂ} {w : Y → ℂ} {z : M.BC → ℂ}

def coeffL (v : U → ℂ) (t : M.AB) := star (M.L.vec t) ⬝ᵥ v

def coeffR (w : Y → ℂ) (t : M.AC) := star (M.R.vec t) ⬝ᵥ w

theorem read_left (h : ∀ x y, (∑ s, M.kraus s x y * z s) = v x * w y)
    (t : M.AB) (y : Y) : coeffL M v t * w y = row M z t y := by
  unfold coeffL dotProduct
  simp only [Finset.sum_mul,mul_assoc,← h,rearrange,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (s : M.AB) :
      (∑ x, star (M.L.vec t) x * (M.L.vec s x * row M z s y)) =
        (if t = s then 1 else 0) * row M z s y := by
    rw [← M.L.orth t s,dotProduct,Finset.sum_mul]
    simp only [mul_assoc]
  simp only [he]
  simp

theorem read_pair (h : ∀ x y, (∑ s, M.kraus s x y * z s) = v x * w y)
    (i : Fin M.n) (a d : M.A i) (b : M.B i) (c : M.C i) :
    coeffL M v ⟨i,a,b⟩ * coeffR M w ⟨i,d,c⟩ =
      if d = a then scale M i a b c * z ⟨i,b,c⟩ else 0 := by
  let t : M.AC := ⟨i,d,c⟩
  change _ * (star (M.R.vec t) ⬝ᵥ w) = _
  unfold dotProduct
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (coeffL M v ⟨i,a,b⟩),read_left M h,row,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (e : M.C i) :
      (∑ y, star (M.R.vec t) y * (scale M i a b e * z ⟨i,b,e⟩ * M.R.vec ⟨i,a,e⟩ y)) =
        scale M i a b e * z ⟨i,b,e⟩ * (if t = ⟨i,a,e⟩ then 1 else 0) := by
    rw [← M.R.orth t ⟨i,a,e⟩,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => mul_left_comm _ _ _)
  simp only [he,t,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,eq_self,true_and]
  by_cases had : d = a <;> simp [had]

theorem active (h : ∀ x y, (∑ s, M.kraus s x y * z s) = v x * w y)
    (hv : v ≠ 0) (hw : w ≠ 0) : ∃ s, z s ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hw
  by_contra! he
  exact mul_ne_zero hx hy (by simp only [← h,he,mul_zero,Finset.sum_const_zero])

theorem singleton (h : ∀ x y, (∑ s, M.kraus s x y * z s) = v x * w y)
    {i : Fin M.n} {b : M.B i} {c : M.C i} (hz : z ⟨i,b,c⟩ ≠ 0) :
    Subsingleton (M.A i) ∧ ∀ a, coeffL M v ⟨i,a,b⟩ ≠ 0 := by
  have hl (a : M.A i) : coeffL M v ⟨i,a,b⟩ ≠ 0 ∧ coeffR M w ⟨i,a,c⟩ ≠ 0 := by
    rw [← mul_ne_zero_iff,read_pair M h]
    simpa only [↓reduceIte] using mul_ne_zero (scale_ne M i a b c) hz
  refine ⟨⟨fun a d => ?_⟩,fun a => (hl a).1⟩
  by_contra hn
  apply mul_ne_zero (hl d).1 (hl a).2
  simp only [read_pair M h,hn,↓reduceIte]

theorem column {i : Fin M.n} (ha : Subsingleton (M.A i)) (a : M.A i)
    (b : M.B i) (c : M.C i) :
    Contains M.rho (M.L.vec ⟨i,a,b⟩) (M.R.vec ⟨i,a,c⟩) := by
  classical
  apply (contains_iff M.kraus _ _).mpr
  let s : M.BC := ⟨i,b,c⟩
  refine ⟨Pi.single s (scale M i a b c)⁻¹,fun x y => ?_⟩
  rw [Finset.sum_eq_single s]
  · rw [Pi.single_eq_same,Blocks.kraus,Matrix.of_apply]
    unfold s
    rw [Finset.sum_eq_single a]
    · change scale M i a b c * _ * _ * (scale M i a b c)⁻¹ = _
      rw [mul_assoc (scale M i a b c),mul_comm _ (scale M i a b c)⁻¹,
        ← mul_assoc,inv_mul_cancel₀ (scale_ne M i a b c),one_mul]
    · intro d _ hd
      exact False.elim (hd (ha.elim d a))
    · exact fun he => (he (Finset.mem_univ _)).elim
  · intro t _ ht
    simp only [Pi.single_eq_of_ne ht,mul_zero]
  · exact fun he => (he (Finset.mem_univ _)).elim

theorem anchor (h : Contains M.rho v w) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ i, ∀ (a : M.A i) (b : M.B i), Contains M.rho (M.L.vec ⟨i,a,b⟩) w := by
  obtain ⟨z,hz⟩ := (contains_iff M.kraus v w).mp h
  obtain ⟨⟨i,b,c⟩,hc⟩ := active M hz hv hw
  obtain ⟨ha,hl⟩ := singleton M hz hc
  refine ⟨i,fun a b' => ?_⟩
  let u := M.L.vec ⟨i,a,b'⟩
  let d := coeffL M v ⟨i,a,b⟩
  let q (e : M.C i) := d⁻¹ * (scale M i a b e * z ⟨i,b,e⟩)
  have he : (fun p : U × Y => u p.1 * w p.2) =
      ∑ e : M.C i, q e • (fun p : U × Y => u p.1 * M.R.vec ⟨i,a,e⟩ p.2) := by
    funext p
    have hx : w p.2 = d⁻¹ * row M z ⟨i,a,b⟩ p.2 := by
      rw [← read_left M hz]
      exact (inv_mul_cancel_left₀ (hl a) _).symm
    rw [hx]
    simp only [row,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,q]
    exact Finset.sum_congr rfl (fun e _ => by ac_rfl)
  change (fun p : U × Y => u p.1 * w p.2) ∈ LinearMap.range M.rho.mulVecLin
  rw [he]
  exact Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ (column M ha a b' e))

end MatchedSpace

end Holant.Pauli

