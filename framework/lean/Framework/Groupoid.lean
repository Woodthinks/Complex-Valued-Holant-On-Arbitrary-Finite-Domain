import Framework.Projector
import Framework.Lift

/-! Reversible corners on a rectangular cut. A single interpolated
inverse supplies every new operation. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Chain
open Matrix Holant.Interpolation

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

theorem Stable.positive {T U : Matrix D D ℂ} {n : ℕ}
    (h : Stable T U n) (ht : trace T ≠ 0) : 0 < (U*T).rank := by
  by_contra! h0
  have z : U*T = 0 := idempotent_of_trace_zero h.idempotent (by
    rw [Oracle.Chart.idempotent_trace _ h.idempotent,Nat.eq_zero_of_le_zero h0,Nat.cast_zero])
  have zn : T ^ n = 0 := by rw [← h.acts (le_refl n),z,zero_mul]
  exact ht (isNilpotent_trace_of_isNilpotent ⟨n,zn⟩).eq_zero

/-- A rectangular partial inverse and the associated visible idempotents. -/
structure Corner (T : Matrix E D ℂ) (v : Matrix D E ℂ) : Prop where
  inverse : v*T*v = v
  pos : 0 < (v*T).rank

omit [DecidableEq D] [DecidableEq E] in
theorem Corner.identities {T : Matrix E D ℂ} {v : Matrix D E ℂ} (h : Corner T v) :
    let e := v*T
    let f := T*v
    let u := T*e
    e*e=e ∧ f*f=f ∧ u=f*T ∧ u*v=f ∧ v*u=e ∧
      e*v=v ∧ v*f=v ∧ 0 < e.rank ∧ e.rank=f.rank ∧ e.rank ≤ T.rank := by
  dsimp only
  have eq := h.inverse
  have he : v*T*(v*T) = v*T := by rw [← Matrix.mul_assoc,eq]
  have hf : T*v*(T*v) = T*v := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc v T,eq]
  have ra : (v*T).rank ≤ (T*v).rank := by
    calc
      _ = (v*(T*v)*T).rank := by rw [← Matrix.mul_assoc v T,eq]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have rb : (T*v).rank ≤ (v*T).rank := by
    calc
      _ = (T*(v*T)*v).rank := by rw [Matrix.mul_assoc,eq]
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨he,hf,(Matrix.mul_assoc _ _ _).symm,?_,?_,eq,?_,h.pos,le_antisymm ra rb,
    rank_mul_le_right _ _⟩
  · rw [Matrix.mul_assoc,eq]
  · rw [← Matrix.mul_assoc,he]
  · rw [← Matrix.mul_assoc,eq]

omit [DecidableEq E] in
theorem descent (T : Matrix E D ℂ) (Y : Matrix D E ℂ) (ht : trace (Y*T) ≠ 0) :
    ∃ U : Matrix D D ℂ, Corner T (U*Y) ∧
      ∀ b, tab U ∈ cone ((fun k : ℕ => tab ((Y*T)^k)) '' Set.Ici b) := by
  obtain ⟨n,U,h⟩ := exists_stable (Y*T)
  refine ⟨U,⟨?_,?_⟩,fun b => ?_⟩
  · rw [Matrix.mul_assoc U Y T,← Matrix.mul_assoc,h.acts_self]
  · rw [Matrix.mul_assoc]
    exact h.positive ht
  · simpa using h.available b 0

end Holant.Framework.Chain
