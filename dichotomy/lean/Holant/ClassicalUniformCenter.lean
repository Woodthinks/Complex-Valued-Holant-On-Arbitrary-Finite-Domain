import Holant.ClassicalHistory
import Holant.ClassicalSectorPowerScaling
import Holant.ClassicalRouteLines

/-! The uniform center operation: rearrange the projection onto the
input projections, take the range support, sandwich the original
projection, and take its support. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev H := X × X
abbrev HH := H (X := X) × H (X := X)

/-- Rearrangement from vectors of operators on H to vectors of
left-right multiplication operators on H. -/
def rearrange (P : Op (HH (X := X))) : Op (HH (X := X)) :=
  fun ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩ => P ((a,b),(c,d)) ((e,f),(g,h))

def rangeGram (P : Op (HH (X := X))) : Op (HH (X := X)) :=
  rearrange P * (rearrange P)ᴴ

omit [Fintype X] [DecidableEq X] in
theorem rearrange_smul (c : ℂ) (P : Op (HH (X := X))) :
    rearrange (c • P) = c • rearrange P := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c',g⟩,⟨d,h⟩⟩
  rfl

omit [Fintype X] in
/-- The full-matrix input reshuffles to the identity operator. -/
theorem rearrange_outer_one : rearrange (Channel.outer (1 : Op (H (X := X)))) = 1 := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  change (1 : Op (H (X := X))) (a,b) (c,d) * star ((1 : Op (H (X := X))) (e,f) (g,h)) = _
  simp only [Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

omit [DecidableEq X] in
theorem rangeGram_positive (P : Op (HH (X := X))) : (rangeGram P).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

def rangeSupport (P : Op (HH (X := X))) : Op (HH (X := X)) :=
  powerAt (rangeGram_positive P) 0

theorem rangeSupport_positive (P : Op (HH (X := X))) : (rangeSupport P).PosSemidef :=
  powerAt_pos (rangeGram_positive P) 0

theorem rangeSupport_outer_one (c : ℂ) (nonzero : c ≠ 0) :
    rangeSupport (c • Channel.outer (1 : Op (H (X := X)))) = 1 := by
  let P := c • Channel.outer (1 : Op (H (X := X)))
  have gram : rangeGram P = (c * star c) • (1 : Op (HH (X := X))) := by
    simp [P,rangeGram,rearrange_smul,rearrange_outer_one,Matrix.conjTranspose_smul,
      smul_smul,mul_comm]
  have positive : ((c * star c) • (1 : Op (HH (X := X)))).PosSemidef :=
    gram ▸ rangeGram_positive P
  have same : powerAt (rangeGram_positive P) 0 = powerAt positive 0 :=
    History.power_eq _ _ gram 0
  have support := Pauli.powerAt_zero_smul (Matrix.PosSemidef.one : (1 : Op (HH (X := X))).PosSemidef)
    (mul_ne_zero nonzero (star_ne_zero.mpr nonzero)) positive
  change powerAt (rangeGram_positive P) 0 = 1
  rw [same,support,powerAt_zero Matrix.PosDef.one]

def centerGram (P : Op (HH (X := X))) :=
  (rangeSupport P)ᴴ * P * rangeSupport P

theorem centerGram_positive {P : Op (HH (X := X))} (positive : P.PosSemidef) :
    (centerGram P).PosSemidef := positive.conjTranspose_mul_mul_same (rangeSupport P)

def center (P : Op (HH (X := X))) (positive : P.PosSemidef) : Op (HH (X := X)) :=
  powerAt (centerGram_positive positive) 0

theorem center_of_scalar_sandwich {P : Op (HH (X := X))}
    (positive : P.PosSemidef) (idempotent : P * P = P)
    {c : ℂ} (nonzero : c ≠ 0) (sandwich : centerGram P = c • P) :
    center P positive = P := by
  have scaledPositive : (c • P).PosSemidef := sandwich ▸ centerGram_positive positive
  have support : SupportOf P P :=
    ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  have fixed : powerAt positive 0 = P := (support.eq_powerAt positive).symm
  unfold center
  have scaled := Pauli.powerAt_zero_smul positive nonzero scaledPositive
  have same : powerAt (centerGram_positive positive) 0 = powerAt scaledPositive 0 := by
    apply History.power_eq _ _ sandwich
  exact same.trans (scaled.trans fixed)

theorem center_of_range_one {P : Op (HH (X := X))}
    (positive : P.PosSemidef) (idempotent : P * P = P)
    (range : rangeSupport P = 1) : center P positive = P := by
  apply center_of_scalar_sandwich positive idempotent (c := 1) one_ne_zero
  simp [centerGram,range]

/-- For the full identity input the uniform operation returns the
scalar line encoded by its original projection. -/
theorem center_full {c : ℂ} (nonzero : c ≠ 0)
    (positive : (c • Channel.outer (1 : Op (H (X := X)))).PosSemidef)
    (idempotent : (c • Channel.outer (1 : Op (H (X := X)))) *
      (c • Channel.outer (1 : Op (H (X := X)))) = c • Channel.outer (1 : Op (H (X := X)))) :
    center (c • Channel.outer (1 : Op (H (X := X)))) positive =
      c • Channel.outer (1 : Op (H (X := X))) :=
  center_of_range_one positive idempotent (rangeSupport_outer_one c nonzero)

/-- A projection that is an eigenvector of the rearrangement with
nonzero eigenvalue is a fixed point of the uniform center operation. -/
theorem center_of_rearrange_scalar {P : Op (HH (X := X))}
    (positive : P.PosSemidef) (idempotent : P * P = P)
    {c : ℂ} (nonzero : c ≠ 0) (eigen : rearrange P = c • P) :
    center P positive = P := by
  have gram : rangeGram P = (c * star c) • P := by
    simp [rangeGram,eigen,Matrix.conjTranspose_smul,positive.isHermitian.eq,
      idempotent,smul_smul,mul_comm]
  have scaledPositive : ((c * star c) • P).PosSemidef := gram ▸ rangeGram_positive P
  have same : powerAt (rangeGram_positive P) 0 = powerAt scaledPositive 0 :=
    History.power_eq _ _ gram 0
  have supportP : SupportOf P P := ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  have range : rangeSupport P = P := by
    unfold rangeSupport
    rw [same,Pauli.powerAt_zero_smul positive (mul_ne_zero nonzero (star_ne_zero.mpr nonzero))
      scaledPositive,← supportP.eq_powerAt positive]
  apply center_of_scalar_sandwich positive idempotent (c := 1) one_ne_zero
  simp [centerGram,range,positive.isHermitian.eq,idempotent]

end Holant.Pauli.UniformCenter
