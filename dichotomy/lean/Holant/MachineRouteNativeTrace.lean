import Holant.MachineRoutePoweredEmbedding
import Holant.MachineRouteSpectatorTrace

/-! The partial trace of the regrouped transfer tests the native
partial trace, even on a smaller corner with an identity spectator. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Channel ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {X Y K : Type} [Field K]

private theorem kronecker_nonzero (A : Matrix X X K) (B : Matrix Y Y K) :
    A ⊗ₖ B ≠ 0 ↔ A ≠ 0 ∧ B ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun ha => h (by simp [ha]),fun hb => h (by simp [hb])⟩
  · rintro ⟨ha,hb⟩ hz
    have aa : ∃ i j, A i j ≠ 0 := by
      by_contra! e
      exact ha (Matrix.ext e)
    have bb : ∃ i j, B i j ≠ 0 := by
      by_contra! e
      exact hb (Matrix.ext e)
    obtain ⟨i,j,hi⟩ := aa
    obtain ⟨k,l,hk⟩ := bb
    exact mul_ne_zero hi hk (congrFun (congrFun hz (i,k)) (j,l))

variable [Fintype X] [Fintype Y]

theorem partialTrace_reindex_nonzero (e : Y ≃ X) (T : MapOn X K) :
    partialTrace (T.submatrix (e.prodCongr e) (e.prodCongr e)) ≠ 0 ↔ partialTrace T ≠ 0 := by
  rw [partialTrace_reindex]
  exact not_congr ⟨fun h => Matrix.ext fun i j => by
      have v := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa using v,
    fun h => by rw [h]; rfl⟩

omit [Fintype Y] in
theorem Doubled.partialTrace_nonzero {A : MapOn X K} {T : MapOn (X × X) K}
    (h : Doubled A T) : partialTrace (regroupMap T) ≠ 0 ↔ partialTrace A ≠ 0 := by
  have squares (A : MapOn X K) : partialTrace (alongside A A) ≠ 0 ↔ partialTrace A ≠ 0 := by
    rw [partial_alongside,kronecker_nonzero,and_self]
  cases h with
  | pure M N => rw [regroup_conjugation]; exact squares _
  | reset P Q => rw [regroup_reset]; exact squares _

variable [DecidableEq Y]

theorem partialTrace_embedded_nonzero (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1)
    (T : MapOn Y K) : partialTrace (embeddedMap U V T) ≠ 0 ↔ partialTrace T ≠ 0 := by
  rw [partialTrace_embeddedMap U V h]
  have inv : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul,h,Matrix.transpose_one]
  apply not_congr
  constructor
  · intro hz
    calc
      partialTrace T = (Uᵀ * Vᵀ) * partialTrace T * (Uᵀ * Vᵀ) := by rw [inv,Matrix.one_mul,Matrix.mul_one]
      _ = Uᵀ * (Vᵀ * partialTrace T * Uᵀ) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz,Matrix.mul_zero,Matrix.zero_mul]
  · intro hz
    rw [hz,Matrix.mul_zero,Matrix.zero_mul]

theorem partialTrace_regroup_corner (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1)
    (T : MapOn (Y × Y) K) :
    partialTrace (regroupMap (embeddedMap (between U V) (between V U) T)) ≠ 0 ↔
      partialTrace (regroupMap T) ≠ 0 := by
  rw [regroup_embeddedMap]
  exact partialTrace_embedded_nonzero _ _ (by rw [← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]) _

theorem DoubledWithSpectator.partialTrace_nonzero {A : MapOn X K} {T : MapOn ((X × Y) × (X × Y)) K}
    (h : DoubledWithSpectator A T) (hy : (Fintype.card Y : K) ≠ 0) :
    partialTrace (regroupMap T) ≠ 0 ↔ partialTrace A ≠ 0 := by
  have hy' : Nonempty (Y × Y) := by
    have h := Fintype.card_pos_iff.mp <| Nat.pos_of_ne_zero (fun he => hy (by rw [he,Nat.cast_zero]))
    exact ⟨h.some,h.some⟩
  let : Nonempty (Y × Y) := hy'
  let U := ClassicalSum.Cycle.normalized Y K
  have norm : partialTrace (regroupMap (C U U)) ≠ 0 := by
    rw [regroup_normalized_partial]
    exact smul_ne_zero (pow_ne_zero _ (inv_ne_zero hy)) one_ne_zero
  rw [← partialTrace_reindex_nonzero (Mixing.weave X Y X Y).symm]
  cases h with
  | pure M N =>
    rw [regroup_alongside_conjugation,partial_alongside,kronecker_nonzero,
      and_iff_left norm]
    exact (Doubled.pure M N).partialTrace_nonzero
  | reset P Q =>
    rw [regroup_alongside_reset,partial_alongside,kronecker_nonzero,
      normalized_reset_eq_conjugation hy,and_iff_left norm]
    exact (Doubled.reset P Q).partialTrace_nonzero

end Holant.Oracle.Chart.Transfer
