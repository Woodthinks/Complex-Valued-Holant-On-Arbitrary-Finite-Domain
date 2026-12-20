import Holant.ClassicalSectorTupleAverage

/-! A finite many-to-one line decoder preserves sums after division by
its common nonzero fiber cardinality. -/
set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum
open scoped Classical

variable {A B K : Type} [Fintype A] [Fintype B] [Field K]

def fiberCard (decode : A → B) (b : B) : ℕ :=
  (Finset.univ.filter (fun a => decode a = b)).card

theorem sum_fiber_average (decode : A → B) (n : ℕ)
    (sizes : ∀ b,fiberCard decode b = n) (unit : (n : K) ≠ 0) (f : B → K) :
    (∑ a,(n : K)⁻¹ * f (decode a)) = ∑ b,f b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := decode) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => decode a = b), (n : K)⁻¹ * f b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = (n : K) * ((n : K)⁻¹ * f b) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [show (Finset.univ.filter (fun a => decode a = b)).card = n from sizes b]
    _ = f b := by rw [← mul_assoc,mul_inv_cancel₀ unit,one_mul]

end Holant.ClassicalSum
