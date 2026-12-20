import Holant.MachineRegisteredPullbackLemmas

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A C X Y J K : Type} [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype C] [Fintype X] [Fintype Y]
  [Field J] [Field K] {P Q : Matrix X X K} {R : Matrix Y Y J}


/-- The two gauges at a single numbered physical incidence. -/
def GaugeAt (physical : SlotLift P D) (searched : SlotLift Q D)
    (side : Bool) (letter : D ≃ C) (H L : Matrix C C K) : Prop :=
  ∃ F G : Matrix D D K, F * G = 1 ∧ G * F = 1 ∧
    searched.U = physical.U * stack G F ∧ searched.V = stack F G * physical.V ∧
    H = (if side then Gᵀ else F).submatrix letter.symm letter.symm ∧
    L = (if side then Fᵀ else G).submatrix letter.symm letter.symm

/-- The numerical slot keeps the measured numbering at the branch letter. -/
def NamedAt (searched : SlotLift Q D) (side : Bool) (letter : D ≃ C)
    (idx : Y ≃ X) (φ : J →+* K) (S : SlotLift R C) : Prop :=
  S.U.map φ = (if side then searched.Vᵀ else searched.U).submatrix idx
                 (letter.prodCongr letter).symm ∧
  S.V.map φ = (if side then searched.Uᵀ else searched.V).submatrix
                 (letter.prodCongr letter).symm idx

variable {physical : SlotLift P D} {searched : SlotLift Q D}
  {actual side : Bool} {letter : D ≃ C} {H L : Matrix C C K}
  {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift R C}

theorem GaugeAt.source_pullback [DecidableEq C]
    (g : GaugeAt physical searched actual letter H L)
    (read : NamedAt searched side letter idx φ S)
    (eq : side = actual) (inv : H * L = 1 ∧ L * H = 1) :
    let pull := (S.mapField φ).pullBy H L inv.1 inv.2
    let mask := ((physical.oriented side).retype letter.symm).reindex idx
    pull.U = mask.U ∧ pull.V = mask.V := by
  subst actual
  obtain ⟨F,G,fg,gf,first,second,hH,hL⟩ := g
  exact numbered_pullback F G fg gf physical searched side letter (Equiv.refl _)
    first second idx φ S read H L inv.1 inv.2 hH hL

theorem GaugeAt.target_pullback
    (g : GaugeAt physical searched actual letter H L)
    (read : NamedAt searched side letter idx φ S)
    (eq : (!side) = actual) (align : A ≃ C)
    (inv : (Lᵀ).submatrix align align * (Hᵀ).submatrix align align = 1 ∧
      (Hᵀ).submatrix align align * (Lᵀ).submatrix align align = 1) :
    let pull := ((S.retype align).mapField φ).pullBy
      ((Lᵀ).submatrix align align) ((Hᵀ).submatrix align align) inv.1 inv.2
    let mask := ((physical.oriented side).retype (align.trans letter.symm)).reindex idx
    pull.U = mask.U ∧ pull.V = mask.V := by
  subst actual
  obtain ⟨F,G,fg,gf,first,second,hH,hL⟩ := g
  exact numbered_pullback F G fg gf physical searched side letter align
    first second idx φ S read _ _ inv.1 inv.2
    (transpose_at_opposite side align letter.symm F G hL)
    (transpose_at_opposite side align letter.symm G F hH)

end Holant.Oracle.Transfer.SlotLift
