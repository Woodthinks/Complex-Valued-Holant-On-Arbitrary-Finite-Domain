import Holant.ClassicalRouteIntegralSlice
import Holant.ResidueTerminalMaskFrame
import Holant.MachineTerminalProductSlotEmbedding
import Holant.MachineRouteBridgeGauge

/-! Extend a local slot unit to the physical alphabet, preserving its
same-place integral representative. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Holant.Descent Channel.Filtration.Controlled Channel.Filtration.ReplayOp Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [CommRing R] {A : I → Type} [∀ i,Fintype (A i)]

/-- Put a slot's units on its sector and use one off that sector. -/
def slotUnitExtension (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Rˣ) (x : D) : Rˣ :=
  if h : ∃ w,e w = x then u ((Classical.choose h) i) else 1

omit [Fintype D] in
theorem slotUnitExtension_at (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Rˣ) (w : JointFrame.Word A) :
    slotUnitExtension e i u (e w) = u (w i) := by
  have h : ∃ z,e z = e w := ⟨w,rfl⟩
  rw [slotUnitExtension,dite_eq_left h,e.injective (Classical.choose_spec h)]

omit [Fintype D] in
theorem slotUnitExtension_map {S : Type} [CommRing S] (φ : R →+* S)
    (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Rˣ) (x : D) :
    Units.map φ.toMonoidHom (slotUnitExtension e i u x) =
      slotUnitExtension e i (fun a => Units.map φ.toMonoidHom (u a)) x := by
  unfold slotUnitExtension
  split <;> simp

omit [Fintype D] in
theorem slotUnitExtension_inv (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Rˣ) (x : D) :
    (slotUnitExtension e i u x)⁻¹ = slotUnitExtension e i (fun a => (u a)⁻¹) x := by
  unfold slotUnitExtension
  split <;> simp

variable {K : Type} [Field K]

/-- The ambient diagonal restricts to the requested local unit on the
sector inclusion, with all other slot letters untouched. -/
theorem slotUnitExtension_inclusion (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Kˣ) :
    Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K)) * inc K e =
      inc K e * Matrix.diagonal (fun w : JointFrame.Word A => ((u (w i) : Kˣ) : K)) := by
  ext x w
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : x = e w
  · subst x
    simp [slotUnitExtension_at,mul_comm]
  · simp [inc,h]

/-- The ambient diagonal gives exactly the internal reciprocal gauge
on the selected mask slot. -/
theorem slotUnitExtension_route (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Kˣ) :
    let E := inc K e
    let L := Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))
    let R := Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K))
    let H := Matrix.diagonal (fun a => ((u a : Kˣ) : K))
    let H' := Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K))
    stack L R * (stack E Eᵀ * slotEmbedding (A:=A) (K:=K) i) =
      (stack E Eᵀ * slotEmbedding (A:=A) (K:=K) i) * stack H H' := by
  let E := inc K e
  let L := Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))
  let R := Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K))
  let H := Matrix.diagonal (fun a => ((u a : Kˣ) : K))
  let H' := Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K))
  let D₁ := Matrix.diagonal (fun w : JointFrame.Word A => ((u (w i) : Kˣ) : K))
  let D₂ := Matrix.diagonal (fun w : JointFrame.Word A => (((u (w i))⁻¹ : Kˣ) : K))
  have left : L * E = E * D₁ := slotUnitExtension_inclusion e i u
  have right : Eᵀ * R = D₂ * Eᵀ := by
    have h := slotUnitExtension_inclusion e i (fun a => (u a)⁻¹)
    have eq : R * E = E * D₂ := by simpa [R,D₂,slotUnitExtension_inv] using h
    have tr := congrArg Matrix.transpose eq
    simpa only [R,D₂,Matrix.transpose_mul,Matrix.diagonal_transpose] using tr
  calc
    _ = stack (L * E) (Eᵀ * R) * slotEmbedding (A:=A) (K:=K) i := by rw [← Matrix.mul_assoc,stack_mul]
    _ = stack (E * D₁) (D₂ * Eᵀ) * slotEmbedding (A:=A) (K:=K) i := by rw [left,right]
    _ = stack E Eᵀ * (stack D₁ D₂ * slotEmbedding (A:=A) (K:=K) i) := by rw [← Matrix.mul_assoc,stack_mul]
    _ = _ := by
      unfold D₁ D₂
      rw [diagonal_slotEmbedding (A:=A) (K:=K) i
        (fun a => (u a).val) (fun a => ((u a)⁻¹).val),← Matrix.mul_assoc]

/-- The reciprocal ambient unit cancels the native unit that changed
the selected pair into book coordinates. -/
theorem slotUnitExtension_cancel (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Kˣ) :
    let E := inc K e
    let L := Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K))
    let L' := Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))
    let H := Matrix.diagonal (fun a => ((u a : Kˣ) : K))
    let H' := Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K))
    (stack L L' * (stack E Eᵀ * slotEmbedding (A:=A) (K:=K) i)) * stack H H' =
      stack E Eᵀ * slotEmbedding (A:=A) (K:=K) i := by
  have route := slotUnitExtension_route e i (fun a => (u a)⁻¹)
  have diag := Oracle.Transfer.diagonal_units_inverse u
  have route' : stack
      (Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K)))
      (Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))) *
      (stack (inc K e) (inc K e)ᵀ * slotEmbedding (A:=A) (K:=K) i) =
    (stack (inc K e) (inc K e)ᵀ * slotEmbedding (A:=A) (K:=K) i) *
      stack (Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K)))
        (Matrix.diagonal (fun a => ((u a : Kˣ) : K))) := by
    simpa only [← slotUnitExtension_inv,inv_inv] using route
  dsimp only
  rw [route',Matrix.mul_assoc _ (stack _ _) (stack _ _),stack_mul,diag.1,stack_one,Matrix.mul_one]

/-- The dual cancellation for the normalized mask readback. -/
theorem slotUnitExtension_cancel_back (e : JointFrame.Word A ↪ D) (i : I) (u : A i → Kˣ) :
    let E := inc K e
    let L := Matrix.diagonal (fun x => (((slotUnitExtension e i u x)⁻¹ : Kˣ) : K))
    let L' := Matrix.diagonal (fun x => ((slotUnitExtension e i u x : Kˣ) : K))
    let H := Matrix.diagonal (fun a => ((u a : Kˣ) : K))
    let H' := Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K))
    (stack H' H * (slotReadback (A := A) (K:=K) i * stack Eᵀ E)) * stack L' L =
      slotReadback (A := A) (K:=K) i * stack Eᵀ E := by
  have stackTranspose {X Y : Type} (U : Matrix X Y K) (V : Matrix Y X K) :
      (stack U V)ᵀ = stack Uᵀ Vᵀ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  have forward := slotUnitExtension_cancel e i (fun a => (u a)⁻¹)
  have h := congrArg Matrix.transpose forward
  simp only [Matrix.transpose_mul,stackTranspose,Matrix.diagonal_transpose,
    Matrix.transpose_transpose,← slotUnitExtension_inv,inv_inv] at h
  simpa only [slotReadback,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc] using
    congrArg (fun M => (Fintype.card (Rest A i) : K)⁻¹ • M) h

variable (ν : Place K)

/-- The same construction over the valuation ring is available in
both its complex and residue interpretations. -/
theorem slotUnitExtension_along (e : JointFrame.Word A ↪ D) (i : I) (u : A i → ν.Aˣ) :
    Along ν
      (Matrix.diagonal (fun x => ν.A.subtype (slotUnitExtension e i u x).val))
      (Matrix.diagonal (fun x => ν.reduce (slotUnitExtension e i u x).val)) ∧
    Along ν
      (Matrix.diagonal (fun x => ν.A.subtype ((slotUnitExtension e i u x)⁻¹).val))
      (Matrix.diagonal (fun x => ν.reduce ((slotUnitExtension e i u x)⁻¹).val)) := by
  exact ⟨Along.unit_diagonal ν (slotUnitExtension e i u),
    Along.unit_diagonal_inverse ν (slotUnitExtension e i u)⟩

end Holant.Oracle.Chart.Transfer
