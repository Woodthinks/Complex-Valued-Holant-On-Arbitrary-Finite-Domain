import Holant.RankSide

/-! Ordinary returns with a cleared positive integral factor. This lets
the two sides of a pair use different numbers of identity sites while
retaining the number field of the original labels. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Channel.Register Matrix
variable {X : Type} [Fintype X] [DecidableEq X]

def denominators (R : Submonoid (Mat X)) : Submonoid (Mat X) where
  carrier := {M | ∃ n : ℕ, 0 < n ∧ (n : ℂ) • M ∈ R}
  mul_mem' := by
    rintro M N ⟨a,ha,hm⟩ ⟨b,hb,hn⟩
    refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
    rw [Nat.cast_mul,← smul_smul,← Matrix.mul_smul,← Matrix.smul_mul]
    exact R.mul_mem hm hn
  one_mem' := ⟨1,Nat.one_pos,by rw [Nat.cast_one,one_smul];exact R.one_mem⟩

variable {R : Submonoid (Mat X)} {M : Mat X}

theorem denominators_le (R : Submonoid (Mat X)) : R ≤ denominators R :=
  fun M h => ⟨1,Nat.one_pos,by rw [Nat.cast_one,one_smul];exact h⟩

theorem denominators_common (h : Common (Carr R)) : Common (Carr (denominators R)) := by
  obtain ⟨K,hK,g⟩ := h
  refine ⟨K,hK,?_⟩
  rintro M ⟨n,hn,hM⟩ i j
  have t := K.mul_mem (K.inv_mem (K.natCast_mem n)) (g _ hM i j)
  rwa [Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')] at t

theorem denominators_seen : Seen (denominators R) M ↔ Seen R M := by
  refine ⟨?_,seen_mono (denominators_le _)⟩
  intro h
  apply cone_mono _ h
  rintro _ ⟨U,⟨n,hn,hm⟩,rfl⟩
  have t := cone_smul (seen hm) (n:ℂ)⁻¹
  change ((n:ℂ)⁻¹ • (n:ℂ) • tab U) ∈ _ at t
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at t

end Holant.Rank
