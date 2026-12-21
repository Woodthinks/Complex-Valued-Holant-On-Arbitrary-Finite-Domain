import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Integral idempotents keep their ranks when the residue
characteristic exceeds the ambient dimension. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
open Matrix

variable {D R K L : Type} [Fintype D] [DecidableEq D]
  [CommRing R] [Field K] [Field L]

theorem idempotent_trace (P : Matrix D D K) (h : P * P = P) :
    P.trace = (P.rank : K) := by
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, h]
  have pr := (LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hi
  rw [← Matrix.trace_toLin'_eq, pr.trace, Matrix.toLin'_apply', Matrix.rank]

theorem idempotent_rank_specializes {p : ℕ} [CharP L p]
    (hp : Fintype.card D < p) (ι : R →+* K) (ρ : R →+* L)
    (hi : Function.Injective ι) (P : Matrix D D R)
    (h : P.map ι * P.map ι = P.map ι) :
    (P.map ρ).rank = (P.map ι).rank := by
  have he : P * P = P := by
    ext i j
    apply hi
    exact congrArg (fun M : Matrix D D K => M i j) (Matrix.map_mul.trans h)
  have ht : P.trace = ((P.map ι).rank : R) := by
    apply hi
    rw [AddMonoidHom.map_trace, map_natCast, idempotent_trace _ h]
  have hρ : P.map ρ * P.map ρ = P.map ρ := by rw [← Matrix.map_mul, he]
  have hn : ((P.map ρ).rank : L) = ((P.map ι).rank : L) := by
    rw [← idempotent_trace _ hρ, ← AddMonoidHom.map_trace ρ, ht, map_natCast]
  have hmod : (P.map ρ).rank % p = (P.map ι).rank % p :=
    (CharP.cast_eq_iff_mod_eq L p).mp hn
  rwa [Nat.mod_eq_of_lt ((Matrix.rank_le_card_width (P.map ρ)).trans_lt hp),
    Nat.mod_eq_of_lt ((Matrix.rank_le_card_width (P.map ι)).trans_lt hp)] at hmod

end Holant.Oracle.Chart
