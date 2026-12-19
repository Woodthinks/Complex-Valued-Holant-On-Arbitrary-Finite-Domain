import Holant.QuadraticProbeGauss

/-! An integral change of basis with integral inverse preserves the
existence of a unit coordinate. A quadratic chart then propagates that
valuation to all its nonzero coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Descent.Place
open Matrix
open scoped Classical

variable {D E K : Type} [Field K] [Fintype D] [Fintype E] (v : Place K)

theorem unit_coordinate_of_inverse {U : Matrix D E ℂ} {V : Matrix E D ℂ} {x : D → ℂ}
    (huv : U * V = 1) (hu : ∀ i j, U i j ∈ v.A) (hv : ∀ i j, V i j ∈ v.A)
    (hx : ∀ i, x i ∈ v.A) (live : ∃ i, v.A.valuation (x i) = 1) :
    ∃ j, v.A.valuation ((V *ᵥ x) j) = 1 := by
  let U' : Matrix D E v.A := Matrix.of fun i j => ⟨U i j,hu i j⟩
  let V' : Matrix E D v.A := Matrix.of fun i j => ⟨V i j,hv i j⟩
  let x' (i : D) : v.A := ⟨x i,hx i⟩
  have hu' : U'.map v.A.subtype = U := rfl
  have hv' : V'.map v.A.subtype = V := rfl
  have h : U' * V' = 1 := by
    apply Matrix.ext
    intro i j
    apply Subtype.val_injective
    have e := congrArg (fun A : Matrix D D ℂ => A i j) huv
    rw [← hu',← hv',← Matrix.map_mul,← Matrix.map_one v.A.subtype (map_zero _) (map_one _)] at e
    exact e
  obtain ⟨i,hi⟩ := live
  have hwrite (j : E) : ((V' *ᵥ x') j : ℂ) = (V *ᵥ x) j := by
    change v.A.subtype ((V' *ᵥ x') j) = _
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]
    rfl
  have hread (j : D) : v.reduce ((U' *ᵥ (V' *ᵥ x')) j) = v.reduce (x' j) := by
    rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  by_contra! hz
  apply (v.unit_iff (x' i)).mpr hi
  rw [← hread i]
  change v.reduce (∑ j, U' i j * (V' *ᵥ x') j) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hh := hz j
  rw [← hwrite j] at hh
  rw [map_mul,not_ne_iff.mp (mt (v.unit_iff ((V' *ᵥ x') j)).mp hh),mul_zero]

end Holant.Descent.Place

namespace Holant.Quadratic.Chart
open scoped Classical

variable {G K : Type} [AddCommGroup G] [Fintype G] [Field K] {z : G → ℂ} {t : G}
  (h : Chart z t) (v : Descent.Place K)

include h in
theorem all_valuations (j : G) (hj : z j ≠ 0) :
    v.A.valuation (z j) = v.A.valuation (z t) ∧
      v.A.valuation (star (z j)) = v.A.valuation (star (z t)) := by
  let u : h.H := ⟨j-t,(h.live_iff j).mp hj⟩
  have hu : t + (u : G) = j := add_sub_cancel _ _
  have he := h.phase_value u
  rw [hu] at he
  let _ : Fintype h.H := Fintype.ofFinite _
  let m := Fintype.card h.H
  have hpow := h.phase.value_pow_exponent_sq (m := m) (fun _ => card_nsmul_eq_zero) u
  have hm : m * m ≠ 0 := mul_ne_zero Fintype.card_pos.ne' Fintype.card_pos.ne'
  have hs : star (h.phase.val u) ^ (m*m) = 1 := by rw [← star_pow,hpow,star_one]
  rw [he,star_mul,map_mul,map_mul,Phase.valuation_of_power v hm hpow,
    Phase.valuation_of_power v hm hs,mul_one,one_mul]
  exact ⟨rfl,rfl⟩

include h in
theorem units_of_two_coordinates (live : ∃ i, v.A.valuation (z i) = 1)
    (dual : ∃ j, v.A.valuation (star (z j)) = 1) (i : G) (hi : z i ≠ 0) :
    v.A.valuation (z i) = 1 ∧ v.A.valuation (star (z i)) = 1 := by
  obtain ⟨j,hj⟩ := live
  obtain ⟨l,hl⟩ := dual
  have hj' : z j ≠ 0 := by intro e; simp [e] at hj
  have hl' : z l ≠ 0 := by intro e; simp [e] at hl
  obtain ⟨ha,hb⟩ := h.all_valuations v i hi
  exact ⟨ha.trans ((h.all_valuations v j hj').1.symm.trans hj),
    hb.trans ((h.all_valuations v l hl').2.symm.trans hl)⟩

end Holant.Quadratic.Chart
