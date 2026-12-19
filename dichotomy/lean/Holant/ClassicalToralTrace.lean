import Holant.ClassicalToralBond
import Holant.ChannelFlagLink

/-!
# Passage of toral coordinates through a bond

An invertible pair gives a bijection matching nonzero coefficients.
A constant sum of the two weights must vanish when both weights are
centered, by summing over this bijection.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Change.Paired

open Matrix Channel Gauge Bundle
open scoped MatrixOrder ComplexOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j)

open Channel.Filtration

def link : Link.Map ℂ (D j) (D i) where
  val := Q.W
  back := (↑(Q.inv.unit⁻¹) : Op (D i)).submatrix Q.align.symm (Equiv.refl _)
  val_back := by
    let V := (↑(Q.inv.unit⁻¹) : Op (D i))
    have h : Q.W.submatrix (Equiv.refl _) Q.align * V = 1 := Q.inv.unit.val_inv
    have t := congrArg (fun M : Op (D i) => M.submatrix (Equiv.refl _) (Equiv.refl _)) h
    rw [Matrix.submatrix_mul _ _ _ Q.align.symm _ Q.align.symm.bijective,
      Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] at t
    simp only [Function.comp_def, Equiv.refl_apply, Equiv.apply_symm_apply] at t
    exact t
  back_val := by
    let V := (↑(Q.inv.unit⁻¹) : Op (D i))
    have h : V * Q.W.submatrix (Equiv.refl _) Q.align = 1 := Q.inv.unit.inv_val
    have t := congrArg (fun M : Op (D i) => M.submatrix Q.align.symm Q.align.symm) h
    rw [Matrix.submatrix_mul _ _ _ (Equiv.refl _) _ (Equiv.refl _).bijective,
      Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] at t
    simp only [Function.comp_def, Equiv.refl_apply, Equiv.apply_symm_apply] at t
    exact t

variable (F : ∀ k, Rot (D k))

def rotated : Link.Map ℂ (D j) (D i) :=
  let L : Link.Map ℂ (D i) (D i) := ⟨(F i).valᴴ,(F i).val,
    rot_left _,rot_right _⟩
  let R : Link.Map ℂ (D j) (D j) := ⟨(F j).valᴴᵀ,(F j).valᵀ,
    by rw [← Matrix.transpose_mul,rot_right, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul,rot_left, Matrix.transpose_one]⟩
  (L.comp Q.link).comp R

theorem constant_on_pair (p : ∀ k, D k → ℝ) (b : ℝ) (hf : f ≠ 0)
    (hc : ∀ x, Torus.turn F f x ≠ 0 → (∑ k, p k (x k)) = b) :
    ∃ d, ∀ x y, (Q.rotated F).val x y ≠ 0 → p i x + p j y = d := by
  have hn : Torus.turn F f ≠ 0 := fun hz => hf (by rw [← Torus.back F f, hz, Matrix.mulVec_zero])
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  let U := fun k => (F k).valᴴ
  let z := (view D (Other i j)).read a
  change (kron U *ᵥ f) a ≠ 0 at ha
  rw [Q.change_pair] at ha
  have hv : Q.spectator U z ≠ 0 := right_ne_zero_of_mul ha
  refine ⟨b - ∑ k ∈ Other i j, p k (a k), ?_⟩
  intro x y hxy
  let M := (one D j).add i (by simp [Q.distinct])
  let N := view D (Other i j)
  let a' := (M.split N rfl).symm ((x,y),z)
  obtain ⟨h,hz⟩ := M.read_split N rfl (x,y) z
  change (a' i,a' j) = (x,y) at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  change (view D (Other i j)).read a' = z at hz
  have hu : Torus.turn F f a' ≠ 0 := by
    change (kron U *ᵥ f) a' ≠ 0
    rw [Q.change_pair,hx,hy,hz]
    exact mul_ne_zero hxy hv
  have hs := hc a' hu
  rw [← Finset.sum_add_sum_compl {i,j} (fun k => p k (a' k)),
    Finset.sum_insert (show i ∉ ({j} : Finset I) by simp [Q.distinct]),
    Finset.sum_singleton, hx, hy] at hs
  rw [eq_sub_iff_add_eq, ← hs]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k hk =>
    congrArg (p k) ((N.eq a' a).mp hz k hk).symm)

theorem centered_on_pair (p : ∀ k, D k → ℝ) (hp : ∀ k, ∑ x, p k x = 0)
    (b : ℝ) (hf : f ≠ 0) (hc : ∀ x, Torus.turn F f x ≠ 0 → (∑ k, p k (x k)) = b) :
    ∀ x y, (Q.rotated F).val x y ≠ 0 → p i x + p j y = 0 := by
  obtain ⟨d, hd⟩ := Q.constant_on_pair F p b hf hc
  obtain ⟨e, he⟩ := (Q.rotated F).matching
  have g := Finset.sum_congr (s₁ := Finset.univ) rfl fun y _ => hd _ _ (he y)
  rw [Finset.sum_add_distrib, e.sum_comp, hp, hp, zero_add, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at g
  have hd' : d = 0 := (mul_eq_zero.mp g.symm).resolve_left (by
    exact_mod_cast Fintype.card_ne_zero (α := D j))
  exact hd' ▸ hd

end Change.Paired

end Holant.Pauli

