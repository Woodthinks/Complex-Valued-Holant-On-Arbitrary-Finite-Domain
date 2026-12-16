import Holant.ChannelResolution

/-!
# Applying a function of a simultaneous spectral value

At a fixed degree, one polynomial selector per distinct eigenvalue is
enough. This argument allows arbitrary multiplicities, zero blocks and
coincidences among sums in arbitrarily high degrees.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [Fintype X] [DecidableEq X]
variable {T : Submodule ℂ (Op X)} {M N : Op X} {P : I → Op X} {p q : I → ℂ}

omit [Fintype I] in
theorem choose_value (hu : 1 ∈ T) (hm : Multiplicative T) (hM : M ∈ T)
    (hp : ∀ i, M * P i = p i • P i) (z : ℂ) (s : Finset I) :
    ∃ U ∈ T, (∀ i, p i = z → U * P i = P i) ∧
      (∀ i ∈ s, p i ≠ z → U * P i = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,hu,fun i _ => Matrix.one_mul _,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨U,hU,h1,h0⟩ := ih
    by_cases hj : p j = z
    · refine ⟨U,hU,h1,fun i hi he => h0 i ?_ he⟩
      exact (Finset.mem_insert.mp hi).resolve_left (fun e => he (e.symm ▸ hj))
    refine ⟨(z - p j)⁻¹ • (U * M - p j • U),
      T.smul_mem _ (T.sub_mem (hm U hU M hM) (T.smul_mem _ hU)),?_,?_⟩
    · intro i he
      rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.smul_mul,hp i,Matrix.mul_smul,h1 i he,he,
        ← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hj))]
    · intro i hi he
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.smul_mul,hp i,
          Matrix.mul_smul,sub_self,smul_zero]
      · rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.smul_mul,hp i,
          Matrix.mul_smul,h0 i hi he,smul_zero,smul_zero,sub_self,smul_zero]

theorem apply_values (hu : 1 ∈ T) (hm : Multiplicative T) (hM : M ∈ T)
    (hp : ∀ i, M * P i = p i • P i) (hq : ∀ i, N * P i = q i • P i)
    (hs : ∑ i, P i = 1) (he : ∀ i j, p i = p j → q i = q j) : N ∈ T := by
  classical
  have go (s : Finset I) : ∃ U ∈ T, ∀ i ∈ s, U * P i = q i • P i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,hu,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨U,hU,h⟩ := ih
      obtain ⟨V,hV,h1,h0⟩ := choose_value hu hm hM hp (p j) Finset.univ
      refine ⟨U + q j • V - U * V,T.sub_mem (T.add_mem hU (T.smul_mem _ hV))
        (hm U hU V hV),?_⟩
      intro i hi
      rw [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc]
      by_cases hij : p i = p j
      · rw [h1 i hij,he i j hij,add_sub_cancel_left]
      · have hin := (Finset.mem_insert.mp hi).resolve_left (fun e => hij (congrArg p e))
        rw [h0 i (Finset.mem_univ _) hij,Matrix.mul_zero,smul_zero,add_zero,sub_zero,h i hin]
  obtain ⟨U,hU,h⟩ := go Finset.univ
  have hN : N = U := by
    calc
      N = N * ∑ i, P i := by rw [hs,Matrix.mul_one]
      _ = U * ∑ i, P i := by
        rw [Matrix.mul_sum,Matrix.mul_sum]
        exact Finset.sum_congr rfl fun i hi => (hq i).trans (h i hi).symm
      _ = U := by rw [hs,Matrix.mul_one]
  exact hN.symm ▸ hU

theorem Resolution.insert {S : Set (Op X)} (h : Resolution P)
    (h1 : (1 : Op X) ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (hp : spectral P p ∈ tangent S)
    (he : ∀ n : ℕ, ∀ x y : Fin n → I, (∑ i, p (x i)) = (∑ i, p (y i)) →
      (∏ i, q (x i)) = ∏ i, q (y i)) :
    tab (spectral P q) ∈ cone (tab '' S) := by
  apply cone_iff_copies.mpr
  intro n
  exact apply_values (copies_one h1 n) (copies_multiplicative hm n) (hp n)
    (h.sector_insertion p) (h.sector_tensor q) (h.sector_sum n) (he n)

end Holant.Channel.Mixing