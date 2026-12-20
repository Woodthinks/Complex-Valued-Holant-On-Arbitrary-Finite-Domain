import Holant.ClassicalUniformPrefixSpectatorShape
import Holant.ClassicalUniformPrefixLeftCompression

/-! The old marginal rank identity alone forces the scalar central
return. This covers an already dependent position and also the case
where its dimension is one. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing Change
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C D J G H : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype J] [Fintype G] [Fintype H]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq J] [DecidableEq G] [DecidableEq H]
  (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
  (W : Matrix Z (G × H) ℂ)

open History

variable [Nonempty A] [Nonempty B] [Nonempty D] [Nonempty H]

omit [DecidableEq Z] in
theorem saturated_model (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (R : Op ((A × C) × G)) (positive : R.PosSemidef) (norm : trace R = 1)
    (sat : (right (left R)).rank = Fintype.card A * (left R).rank)
    {c : ℝ} (hc : 0 < c) {M : Op ((X × Y) × Z)} (pM : M.PosSemidef)
    (eq : M = (c : ℂ) • present (joint U V) W R)
    (model : Option (Blocks (X × X) (Y × Y)))
    (rho :
      let P := (powerAt (History.positivity M (powerAt (left_pos pM) (-(1/2)))) 0).submatrix
        (weave X X Y Y) (weave X X Y Y)
      branchRho model = (trace P)⁻¹ • P) :
    branchBlockSpan model = scalarSlotCenter U := by
  obtain ⟨n,L,T,positiveDim,iso,pt,full,recovered,old,size⟩ :=
    left_spectral_compression positive norm
  let _ : Nonempty (Fin n) := ⟨⟨0,positiveDim⟩⟩
  have bound : (right (expand L (left T))).rank = Fintype.card A * Fintype.card (Fin n) := by
    rw [old,sat,size,Fintype.card_fin]
  have embed := compressed_filter U V W hu hv hw L iso T pt full hc pM
    (by rw [recovered,eq])
  exact branch_full_of_saturated U V hu hv L iso (left T) bound _
    (filtered_register_live T full) model _
    ((powerAt_pos (History.positivity M (powerAt (left_pos pM) (-(1/2)))) 0).submatrix
      (weave X X Y Y)) rho embed

end Holant.Pauli.Slot.Hilbert
