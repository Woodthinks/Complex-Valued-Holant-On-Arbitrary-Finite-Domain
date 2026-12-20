import Holant.ResidueTerminalPointSpin
import Holant.MachineTerminalAnchorUnit

/-! The inverse formal unit has the same sector restriction as the
inverse of its corresponding point unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
  Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)
local notation "S" => n.scan.Selection

theorem formalOuterUnit_inverse_inclusion {F : Type} [Field F] (φ : n.place.A →+* F)
    (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ) (j : (S).J q.1) :
    let point : (S).Point := ⟨q.1,j,q.2⟩
    let e := PartialGrid.slot (n.placement.viewed.loc q.1) j
    Matrix.diagonal (fun x => φ ((P.formalOuterUnit q h x)⁻¹).val) * inc F e =
      Matrix.diagonal (fun x => φ ((P.pointOuterUnit point (h j) x)⁻¹).val) * inc F e := by
  ext x w
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
  by_cases same : x = n.placement.viewed.loc q.1 ⟨j,w⟩
  · subst x
    rw [P.formalOuterUnit_at q h j w,P.pointOuterUnit_at ⟨q.1,j,q.2⟩ (h j) w]
  · have zero : inc F (PartialGrid.slot (n.placement.viewed.loc q.1) j) x w = 0 := by
      change (if x = n.placement.viewed.loc q.1 ⟨j,w⟩ then (1 : F) else 0) = 0
      exact ite_eq_right same
    rw [zero,mul_zero,mul_zero]

private theorem slotMappedDiagonal {R F : Type} [CommRing R] [Field F]
    {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    {B : A → Type} [∀ a,Fintype (B a)] [∀ a,Nonempty (B a)]
    (φ : R →+* F) (e : Oracle.Chart.JointFrame.Word B ↪ Y) (i : A) (h : B i → Rˣ) :
    let u := slotUnitExtension e i (fun a => (h a)⁻¹)
    let L := Matrix.diagonal (fun x => φ (u x).val)
    let R' := Matrix.diagonal (fun x => φ ((u x)⁻¹).val)
    let U := stack (inc F e) (inc F e)ᵀ * slotEmbedding (A := B) (K := F) i
    let V := slotReadback (K := F) (A := B) i * stack (inc F e)ᵀ (inc F e)
    stack L R' * (U * V) * stack R' L = U * V := by
  let u := slotUnitExtension e i (fun a => (h a)⁻¹)
  let v := slotUnitExtension e i (fun a => Units.map φ.toMonoidHom (h a))
  have image (x : Y) : Units.map φ.toMonoidHom (u x) = (v x)⁻¹ := by
    simp only [u,v,slotUnitExtension_map,slotUnitExtension_inv,map_inv]
  have h₁ : (fun x => φ (u x).val) = fun x => ((v x)⁻¹).val :=
    funext fun x => congrArg Units.val (image x)
  have h₂ : (fun x => φ ((u x)⁻¹).val) = fun x => (v x).val := by
    funext x
    have eq : Units.map φ.toMonoidHom ((u x)⁻¹) = v x := by
      rw [map_inv,image,inv_inv]
    exact congrArg Units.val eq
  change stack (Matrix.diagonal (fun x => φ (u x).val))
      (Matrix.diagonal (fun x => φ ((u x)⁻¹).val)) * _ *
      stack (Matrix.diagonal (fun x => φ ((u x)⁻¹).val))
      (Matrix.diagonal (fun x => φ (u x).val)) = _
  rw [h₁,h₂]
  exact slotUnitExtension_preserves_mask_slot e i (fun a => Units.map φ.toMonoidHom (h a))

/-- A formal frame's combined sector units preserve each of its own
mask slot projectors in either field interpretation. -/
theorem formalOuterUnit_preserves_slot {F : Type} [Field F] (φ : n.place.A →+* F)
    (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ) (j : (S).J q.1) :
    let e := PartialGrid.slot (n.placement.viewed.loc q.1) j
    let outer := Matrix.diagonal (fun x => φ (P.formalOuterUnit q h x).val)
    let outerInv := Matrix.diagonal (fun x => φ ((P.formalOuterUnit q h x)⁻¹).val)
    let U := stack (inc F e) (inc F e)ᵀ * slotEmbedding (A := ((S).item q.1).L.T j) q.2
    let V := slotReadback (K := F) (A := ((S).item q.1).L.T j) q.2 * stack (inc F e)ᵀ (inc F e)
    stack outer outerInv * (U * V) * stack outerInv outer = U * V := by
  let point : (S).Point := ⟨q.1,j,q.2⟩
  let e := PartialGrid.slot (n.placement.viewed.loc q.1) j
  let outer := Matrix.diagonal (fun x => φ (P.formalOuterUnit q h x).val)
  let outerInv := Matrix.diagonal (fun x => φ ((P.formalOuterUnit q h x)⁻¹).val)
  let hlocal := Matrix.diagonal (fun x => φ (P.pointOuterUnit point (h j) x).val)
  let localInv := Matrix.diagonal (fun x => φ ((P.pointOuterUnit point (h j) x)⁻¹).val)
  have left : outer * inc F e = hlocal * inc F e := P.formalOuterUnit_inclusion φ q h j
  have right : outerInv * inc F e = localInv * inc F e := P.formalOuterUnit_inverse_inclusion φ q h j
  have compare := mask_slot_conjugation_agrees e q.2 outer outerInv hlocal localInv
    (by simp [outer]) (by simp [outerInv]) (by simp [hlocal])
    (by simp [localInv]) left right
  exact compare.trans (slotMappedDiagonal φ e q.2 (h j))

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
