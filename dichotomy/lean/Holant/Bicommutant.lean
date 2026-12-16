import Holant.Rotation

/-! An algebraic double commutant argument for finite groups. We average a
linear projection onto the group span over left multiplication. Its column
blocks intertwine the representation. This argument includes representations
with repeated summands and nonfaithful actions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open Matrix Gauge

variable {X H : Type} [Fintype X] [DecidableEq X]
variable (P : M X →ₗ[ℂ] M X)

def block (j k : X) : M X :=
  Matrix.of fun i l => P (Matrix.single l k 1) i j

theorem by_blocks (A : M X) (i j : X) : P A i j = ∑ k, (block P j k * A) i k := by
  have h : A = ∑ k, ∑ l, A l k • (Matrix.single l k 1 : M X) := by
    ext x y
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  conv_lhs => rw [h]
  simp only [Matrix.sum_apply,map_sum,map_smul,Matrix.smul_apply,smul_eq_mul,
    block,Matrix.mul_apply,Matrix.of_apply,mul_comm]

theorem block_comm {A : M X} (h : ∀ B, P (A * B) = A * P B) (j k : X) :
    block P j k * A = A * block P j k := by
  ext i l
  have e := congrArg (fun C : M X => C i j) (h (Matrix.single l k 1))
  change P _ i j = _ at e
  rw [by_blocks] at e
  have hs (N : M X) (x : X) : (N * (Matrix.single l k 1 : M X)) i x =
      if x = k then N i l else 0 := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, eq_comm]
  simp only [← mul_assoc, hs] at e
  rw [Fintype.sum_ite_eq'] at e
  exact e

theorem left_comm {A : M X} (h : ∀ j k, block P j k * A = A * block P j k) (B : M X) :
    P (A * B) = A * P B := by
  ext i j
  rw [by_blocks]
  conv_rhs =>
    rw [Matrix.mul_apply]
    simp only [by_blocks P B, Finset.mul_sum]
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc,h,mul_assoc]; rfl

variable [Group H] (ρ : H → M X)

def hull : Submodule ℂ (M X) := Submodule.span ℂ (Set.range ρ)

omit [Fintype X] [DecidableEq X] [Group H] in
theorem group_mem (g : H) : ρ g ∈ hull ρ :=
  Submodule.subset_span (Set.mem_range_self g)

theorem hull_mul (hm : ∀ g h, ρ (g * h) = ρ g * ρ h) (g : H) {B : M X}
    (hB : B ∈ hull ρ) : ρ g * B ∈ hull ρ := by
  change B ∈ Submodule.span ℂ (Set.range ρ) at hB
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    rw [← hm]
    exact group_mem _ _
  | zero => rw [mul_zero]; exact (hull ρ).zero_mem
  | add _ _ _ _ a b => rw [mul_add]; exact (hull ρ).add_mem a b
  | smul c _ _ a => rw [Matrix.mul_smul]; exact (hull ρ).smul_mem c a

variable [Fintype H]

def average : M X →ₗ[ℂ] M X where
  toFun B := ∑ g, ρ g⁻¹ * P (ρ g * B)
  map_add' A B := by simp only [mul_add,map_add,Finset.sum_add_distrib]
  map_smul' c B := by simp only [RingHom.id_apply,Matrix.mul_smul,map_smul,Finset.smul_sum]

theorem average_comm (hm : ∀ g h, ρ (g * h) = ρ g * ρ h) (g : H) (A : M X) :
    average P ρ (ρ g * A) = ρ g * average P ρ A := by
  change (∑ k, ρ k⁻¹ * P (ρ k * (ρ g * A))) = ρ g * ∑ k, ρ k⁻¹ * P (ρ k * A)
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro k
  change _ = ρ g * (ρ (k*g)⁻¹ * P (ρ (k*g) * A))
  rw [← mul_assoc, ← mul_assoc, ← hm, ← hm]
  simp

/-- Finite-group bicommutant. -/
theorem bicommutant (h1 : ρ 1 = 1) (hm : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (C : M X) (hc : ∀ R : M X, (∀ g, R * ρ g = ρ g * R) → R * C = C * R) :
    C ∈ hull ρ := by
  obtain ⟨Q,hQ⟩ := (hull ρ).exists_isCompl
  let L := (hull ρ).projectionOnto Q hQ
  let R := (hull ρ).subtype.comp L
  have fix (g : H) : R (ρ g) = ρ g := by
    have h : L (ρ g) = ⟨ρ g, group_mem ρ g⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨_,group_mem ρ g⟩
    exact congrArg Subtype.val h
  have hone : average R ρ 1 = (Fintype.card H : ℂ) • (1 : M X) := by
    change ∑ g, ρ g⁻¹ * R (ρ g * 1) = _
    simp only [mul_one,fix, ← hm,inv_mul_cancel,h1,Finset.sum_const,Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have mem : average R ρ C ∈ hull ρ :=
    (hull ρ).sum_mem fun g _ => hull_mul ρ hm g⁻¹ (show R (ρ g * C) ∈ hull ρ from (L _).property)
  have comm := left_comm (average R ρ) (A := C)
    (fun j k => hc _ fun g => block_comm _ (average_comm _ _ hm g) j k) 1
  rw [mul_one,hone,Matrix.mul_smul,mul_one] at comm
  rw [comm] at mem
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using (hull ρ).smul_mem (Fintype.card H : ℂ)⁻¹ mem

end Holant.Invariant
