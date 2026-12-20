import Holant.ClassicalUniformCenter

/-! Rearranging the scalar-line projection produces the identity line
on the larger matrix space. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

omit [Fintype X] [Nonempty X] in
theorem rearrange_scalar_line (c : ℂ) :
    rearrange (Channel.outer (c • Channel.outer (1 : Op X))) =
      (c * star c) • Channel.outer (1 : Op (H (X := X))) := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨g,i⟩,⟨h,j⟩⟩
  change c * ((1 : Op X) a b * star ((1 : Op X) g h)) *
      star (c * ((1 : Op X) e f * star ((1 : Op X) i j))) =
    c * star c * ((1 : Op (H (X := X))) (a,e) (b,f) *
      star ((1 : Op (H (X := X))) (g,i) (h,j)))
  by_cases hab : a = b <;> by_cases hef : e = f <;> by_cases hgh : g = h <;>
    by_cases hij : i = j <;> simp [Matrix.one_apply,hab,hef,hgh,hij]

omit [Nonempty X] in
theorem outer_identity_square :
    Channel.outer (1 : Op (H (X := X))) * Channel.outer (1 : Op (H (X := X))) =
      (Fintype.card (H (X := X)) : ℂ) • Channel.outer (1 : Op (H (X := X))) := by
  rw [Channel.outer,Matrix.vecMulVec_mul_vecMulVec,Channel.pack_trace]
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.trace_one]
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem rangeSupport_scalar_line (c : ℂ) (nonzero : c ≠ 0) :
    rangeSupport (Channel.outer (c • Channel.outer (1 : Op X))) =
      Route.line (Channel.pack (1 : Op (H (X := X)))) := by
  let B : Op (HH (X := X)) := Channel.outer (1 : Op (H (X := X)))
  let z : ℂ := c * star c
  let n : ℂ := Fintype.card (H (X := X))
  have live : z * star z * n ≠ 0 := by
    have hz : z ≠ 0 := mul_ne_zero nonzero (star_ne_zero.mpr nonzero)
    have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact mul_ne_zero (mul_ne_zero hz (star_ne_zero.mpr hz)) hn
  have positive : B.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hermitian : Bᴴ = B := positive.isHermitian.eq
  have gram : rangeGram (Channel.outer (c • Channel.outer (1 : Op X))) =
      (z * star z * n) • B := by
    rw [rangeGram,rearrange_scalar_line]
    change (z • B) * (z • B)ᴴ = (z * star z * n) • B
    rw [Matrix.conjTranspose_smul,hermitian,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    change (z * star z) • (Channel.outer (1 : Op (H (X := X))) *
      Channel.outer (1 : Op (H (X := X)))) = _
    rw [outer_identity_square]
    simp [B,n,smul_smul,mul_assoc]
  have scaledPositive : ((z * star z * n) • B).PosSemidef :=
    gram ▸ rangeGram_positive _
  have same : powerAt (rangeGram_positive (Channel.outer (c • Channel.outer (1 : Op X)))) 0 =
      powerAt scaledPositive 0 := History.power_eq _ _ gram 0
  exact same.trans (Pauli.powerAt_zero_smul positive live scaledPositive)

omit [Nonempty X] in
/-- A rank-one input with nonzero overlap with the selected range line
returns that range line after the RPR support operation. -/
theorem center_rank_one_overlap {P : Op (HH (X := X))}
    (positive : P.PosSemidef) (u v : HH (X := X) → ℂ)
    (input : P = Matrix.vecMulVec u (star u))
    (range : rangeSupport P = Route.line v) (overlap : star v ⬝ᵥ u ≠ 0) :
    center P positive = Route.line v := by
  let R := Route.line v
  have hermitian : Rᴴ = R := (Route.line_pos v).isHermitian.eq
  have fixed : R *ᵥ v = v := Route.line_fixes v
  have left : star v ᵥ* R = star v := by
    simpa only [Matrix.star_mulVec,hermitian] using congrArg star fixed
  have live : R *ᵥ u ≠ 0 := by
    intro zero
    apply overlap
    calc
      star v ⬝ᵥ u = (star v ᵥ* R) ⬝ᵥ u := by rw [left]
      _ = star v ⬝ᵥ (R *ᵥ u) := by rw [Matrix.dotProduct_mulVec]
      _ = 0 := by rw [zero,dotProduct_zero]
  obtain ⟨a,eq⟩ := (Route.line_image v (R *ᵥ u)).mp ⟨u,rfl⟩
  have nonzero : a ≠ 0 := by
    intro zero
    apply live
    rw [eq,zero,zero_smul]
  have sandwich : centerGram P = (a * star a) • Matrix.vecMulVec v (star v) := by
    have back : star u ᵥ* R = star (R *ᵥ u) := by rw [Matrix.star_mulVec,hermitian]
    rw [centerGram,range]
    change Rᴴ * P * R = _
    rw [hermitian,input,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,back,eq]
    ext i j
    simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,Pi.star_apply,
      star_mul',smul_eq_mul]
    ring
  have sourcePositive : (Matrix.vecMulVec v (star v)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star v
  have scaledPositive : ((a * star a) • Matrix.vecMulVec v (star v)).PosSemidef :=
    sandwich ▸ centerGram_positive positive
  have same : powerAt (centerGram_positive positive) 0 = powerAt scaledPositive 0 :=
    History.power_eq _ _ sandwich 0
  exact same.trans (Pauli.powerAt_zero_smul sourcePositive
    (mul_ne_zero nonzero (star_ne_zero.mpr nonzero)) scaledPositive)

theorem center_scalar_line (c : ℂ) (nonzero : c ≠ 0) :
    center (Channel.outer (c • Channel.outer (1 : Op X)))
        (Matrix.posSemidef_vecMulVec_self_star _) =
      Route.line (Channel.pack (1 : Op (H (X := X)))) := by
  let q : Op (H (X := X)) := c • Channel.outer (1 : Op X)
  let u := Channel.pack q
  let v := Channel.pack (1 : Op (H (X := X)))
  have overlap : star v ⬝ᵥ u ≠ 0 := by
    rw [Channel.pack_trace]
    change trace ((1 : Op (H (X := X)))ᴴ * (c • Channel.outer (1 : Op X))) ≠ 0
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,
      Channel.outer,Matrix.trace_vecMulVec,dotProduct_comm,Channel.pack_trace,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.trace_one]
    exact mul_ne_zero nonzero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  apply center_rank_one_overlap (u := u) (v := v)
  · rfl
  · exact rangeSupport_scalar_line c nonzero
  · exact overlap

end Holant.Pauli.UniformCenter
