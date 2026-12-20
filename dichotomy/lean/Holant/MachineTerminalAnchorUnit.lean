import Holant.MachineTerminalSlotUnitExtension

/-! The formal point's diagonal units preserve each actual mask slot
projector, so anchor and reset branches retain their same-place reads. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel.Filtration.Controlled Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Field K] {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

omit [∀ i,Nonempty (A i)] in
/-- Conjugating a sector's mask slot by its native unit leaves the
slot projector unchanged. -/
theorem slotUnitExtension_preserves_mask_slot (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Kˣ) :
    let E := inc K e
    let L := Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K))
    let L' := Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))
    let M := stack E Eᵀ * slotEmbedding (A := A) (K:=K) i
    let N := slotReadback (A := A) (K:=K) i * stack Eᵀ E
    stack L L' * (M * N) * stack L' L = M * N := by
  let E := inc K e
  let L := Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K))
  let L' := Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))
  let M := stack E Eᵀ * slotEmbedding (A := A) (K:=K) i
  let N := slotReadback (A := A) (K:=K) i * stack Eᵀ E
  let H := Matrix.diagonal (fun a => ((u a : Kˣ) : K))
  let H' := Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K))
  have forward : (stack L L' * M) * stack H H' = M := slotUnitExtension_cancel e i u
  have backward : (stack H' H * N) * stack L' L = N := slotUnitExtension_cancel_back e i u
  have units : stack H H' * stack H' H = 1 := by
    rw [stack_mul,(diagonal_units_inverse u).2,stack_one]
  change stack L L' * (M * N) * stack L' L = M * N
  calc
    _ = (stack L L' * M) * (stack H H' * stack H' H) * N * stack L' L := by
      rw [units]
      simp only [Matrix.mul_one,Matrix.mul_assoc]
    _ = ((stack L L' * M) * stack H H') * ((stack H' H * N) * stack L' L) := by
      simp only [Matrix.mul_assoc]
    _ = M * N := by rw [forward,backward]

omit [∀ (i : I), Nonempty (A i)] in
/-- Two ambient diagonal gauges agreeing on a sector inclusion act
identically on both sides of that sector's slot projector. -/
theorem mask_slot_conjugation_agrees (e : JointFrame.Word A ↪ D) (i : I)
    (L R L₀ R₀ : Matrix D D K)
    (l : Lᵀ = L) (r : Rᵀ = R) (l₀ : L₀ᵀ = L₀) (r₀ : R₀ᵀ = R₀)
    (left : L * inc K e = L₀ * inc K e) (right : R * inc K e = R₀ * inc K e) :
    let E := inc K e
    let M := stack E Eᵀ * slotEmbedding (A := A) (K:=K) i
    let N := slotReadback (A := A) (K:=K) i * stack Eᵀ E
    stack L R * (M * N) * stack R L = stack L₀ R₀ * (M * N) * stack R₀ L₀ := by
  let E := inc K e
  have leftT : Eᵀ * L = Eᵀ * L₀ := by
    have h := congrArg Matrix.transpose left
    simpa [E,Matrix.transpose_mul,l,l₀] using h
  have rightT : Eᵀ * R = Eᵀ * R₀ := by
    have h := congrArg Matrix.transpose right
    simpa [E,Matrix.transpose_mul,r,r₀] using h
  have first : stack L R * stack E Eᵀ = stack L₀ R₀ * stack E Eᵀ := by
    rw [stack_mul,stack_mul,left,rightT]
  have second : stack Eᵀ E * stack R L = stack Eᵀ E * stack R₀ L₀ := by
    rw [stack_mul,stack_mul,rightT,left]
  dsimp only
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stack L R) (stack E Eᵀ),first,second,
    Matrix.mul_assoc]


end Holant.Oracle.Chart.Transfer
