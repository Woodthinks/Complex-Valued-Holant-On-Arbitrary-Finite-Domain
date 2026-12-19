import Holant.MachinePureRetained

/-!
# The remaining pure density

The trace over discarded pairs contributes their mass. Normalization
of the original tensor supplies the exact dual to the retained tensor.
The retained tensor itself keeps the original phase.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Bundle
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {s : Finset I}

theorem separated {g : Slice D s → ℂ} {v : Slice D sᶜ → ℂ}
    (h : ∀ a, f a = g ((view D s).read a) * v ((view D sᶜ).read a)) :
    reduced f (view D s) = (∑ z, v z * star (v z)) • vecMulVec g (star g) := by
  ext x y
  rw [reduced_entry f (view D s) (view D sᶜ) rfl,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨hx,hz⟩ := (view D s).read_split (view D sᶜ) rfl x z
  obtain ⟨hy,hw⟩ := (view D s).read_split (view D sᶜ) rfl y z
  rw [h,hx,hz,h,hy,hw,star_mul,Matrix.vecMulVec_apply,Pi.star_apply]
  ac_rfl

namespace Ready.Retained
variable [∀ i, DecidableEq (D i)]
  {h : Ready f} (r : h.Retained s) (Q : h.Family) {z : Config D}

def mass := ∑ y, r.pure Q y * star (r.pure Q y)

theorem density (hz : f z ≠ 0) : reduced f (view D s) =
    r.mass Q • vecMulVec (r.registered Q z) (star (r.registered Q z)) :=
  separated (r.product Q z hz)

theorem norm (hz : f z ≠ 0) :
    (r.mass Q • star (r.registered Q z)) ⬝ᵥ r.registered Q z = 1 := by
  have ht := reduced_trace f (view D s) h.normalized
  rw [r.density Q hz,Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct_comm] at ht
  rwa [smul_dotProduct]

end Ready.Retained
end Holant.Pauli.Change
