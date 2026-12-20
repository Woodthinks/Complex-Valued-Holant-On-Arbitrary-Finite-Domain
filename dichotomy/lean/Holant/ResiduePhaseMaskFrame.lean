import Holant.ResiduePhaseSlotTurn
import Holant.MachineRouteFrameSlot
import Holant.MachineRouteOrientedMaskFrame
/-! The spectator cardinality is the only scalar incurred by orientation.
The inverse scalar occurs on the reverse embedding. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer Oracle.Chart.Transfer Pauli.Route
open scoped Classical

variable {D I K : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {ν : Descent.Place K} {P : Matrix (D × D) (D × D) ℂ}

omit [∀ (i : I), Nonempty (A i)] in
theorem oriented_slot_read (g : (Matrix D D K)ˣ) (U M : Matrix D (Word A) K)
    (N : Matrix (Word A) D K) (inv : N * M = 1) (front : M = g.val * U) (back : N = Uᵀ * g.inv)
    (i : I) (unit : (Fintype.card (Rest A i) : K) ≠ 0) (side : Bool)
    (numeric : Coordinates D K)
    (nu : numeric.U = if side then g.valᵀ else g.inv)
    (nv : numeric.V = if side then g.invᵀ else g.val)
    (c : SlotLift P (A i)) (u : Coordinates D ℂ) (F F' : Matrix (A i) (A i) ℂ)
    (left : Along ν ((u.matrixLift.U * c.U) * between F' F)
      (stack U Uᵀ * slotEmbedding (A := A) i))
    (right : Along ν (between F F' * (c.V * u.matrixLift.V))
      (slotReadback (A := A) i * stack Uᵀ U)) :
    ∃ r : ℂ,∃ hr : r ≠ 0,SlotLift.ReadsFrame ν (c.rescale r hr)
      ((frameRouteSlot M N inv i unit).oriented side) u.matrixLift numeric.matrixLift F F' := by
  let r := if side then (Fintype.card (Rest A i) : ℂ)⁻¹ else 1
  let q := if side then (Fintype.card (Rest A i) : K)⁻¹ else 1
  have read : Scalar ν r q := by
    unfold r q
    split
    · exact (Scalar.nat ν _).inv unit
    · exact ⟨1,map_one _,map_one _⟩
  have qr : q ≠ 0 := by unfold q; split; exact inv_ne_zero unit; exact one_ne_zero
  have hr : r ≠ 0 := (read.good qr).ne
  let mask := (frameRouteSlot M N inv i unit).oriented side
  have eq : numeric.matrixLift.U * mask.U = q • (stack U Uᵀ * slotEmbedding (A := A) i) ∧
      mask.V * numeric.matrixLift.V = q⁻¹ • (slotReadback (A := A) i * stack Uᵀ U) := by
    have inv₀ : g.inv * g.val = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one D K (fun a b => Classical.propDecidable (a=b)) _ _)) := by
      refine g.inv_val.trans ?_
      ext i j
      by_cases eq : i = j <;> simp [Matrix.one_apply,eq]
    have pair := oriented_mask_frame g.val g.inv inv₀ U i unit side
    change stack numeric.U numeric.V * mask.U = _ ∧ mask.V * stack numeric.V numeric.U = _
    rw [nu,nv]
    subst M
    subst N
    cases side <;> exact pair
  refine ⟨r,hr,?_⟩
  change Along ν ((u.matrixLift.U * (r • c.U)) * between F' F) (numeric.matrixLift.U * mask.U) ∧
    Along ν (between F F' * ((r⁻¹ • c.V) * u.matrixLift.V)) (mask.V * numeric.matrixLift.V)
  rw [eq.1,eq.2,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  exact ⟨left.smul read,right.smul (read.inv qr)⟩

end Holant.Oracle.Chart.JointFrame
