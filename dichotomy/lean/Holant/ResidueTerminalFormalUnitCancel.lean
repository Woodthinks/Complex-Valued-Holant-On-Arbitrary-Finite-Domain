import Holant.ResidueTerminalFormalUnitInverse

/-! The fixed spin-frame units cancel the two diagonal factors of each actual slot. -/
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

def unitMatrix {A F : Type} [Field F] (u : A → Fˣ) : Matrix A A F :=
  Matrix.diagonal (fun p => (u p).val)

theorem unitMatrix_eq {A F : Type} [Field F] [DecidableEq A] (u : A → Fˣ) :
    unitMatrix u = Matrix.diagonal (fun p => (u p).val) := by
  ext a b
  by_cases h : a = b <;> simp [unitMatrix,h]

theorem formalOuterUnit_cancels {F : Type} [Field F] (φ : n.place.A →+* F)
    (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ) (j : (S).J q.1) :
    let e := PartialGrid.slot (n.placement.viewed.loc q.1) j
    let outer := Matrix.diagonal (fun x => φ (P.formalOuterUnit q h x).val)
    let outerInv := Matrix.diagonal (fun x => φ ((P.formalOuterUnit q h x)⁻¹).val)
    let Y := ((S).item q.1).L.T j q.2
    let U : Matrix (D × D) (Y × Y) F := stack (inc F e) (inc F e)ᵀ * slotEmbedding (K := F) (A := ((S).item q.1).L.T j) q.2
    let V : Matrix (Y × Y) (D × D) F := slotReadback (K := F) (A := ((S).item q.1).L.T j) q.2 * stack (inc F e)ᵀ (inc F e)
    let H := unitMatrix (fun x => Units.map φ.toMonoidHom (h j x))
    let H' := unitMatrix (fun x => (Units.map φ.toMonoidHom (h j x))⁻¹)
    (stack outer outerInv * U) * stack H H' = U ∧
      (stack H' H * V) * stack outerInv outer = V := by
  let point : (S).Point := ⟨q.1,j,q.2⟩
  let e := PartialGrid.slot (n.placement.viewed.loc q.1) j
  let outer := Matrix.diagonal (fun x => φ (P.formalOuterUnit q h x).val)
  let outerInv := Matrix.diagonal (fun x => φ ((P.formalOuterUnit q h x)⁻¹).val)
  let hlocal := Matrix.diagonal (fun x => φ (P.pointOuterUnit point (h j) x).val)
  let localInv := Matrix.diagonal (fun x => φ ((P.pointOuterUnit point (h j) x)⁻¹).val)
  have left : outer * inc F e = hlocal * inc F e := P.formalOuterUnit_inclusion φ q h j
  have right : outerInv * inc F e = localInv * inc F e := P.formalOuterUnit_inverse_inclusion φ q h j
  let u := fun x => Units.map φ.toMonoidHom (h j x)
  let v := slotUnitExtension e q.2 u
  have image (x : D) : Units.map φ.toMonoidHom (P.pointOuterUnit point (h j) x) = (v x)⁻¹ := by
    simp only [v,pointOuterUnit,point,u,e,slotUnitExtension_map,slotUnitExtension_inv,map_inv]
  have val : hlocal = Matrix.diagonal (fun x => ((v x)⁻¹).val) := by
    apply congrArg Matrix.diagonal
    exact funext fun x => congrArg Units.val (image x)
  have back : localInv = Matrix.diagonal (fun x => (v x).val) := by
    apply congrArg Matrix.diagonal
    funext x
    have eq : Units.map φ.toMonoidHom ((P.pointOuterUnit point (h j) x)⁻¹) = v x := by
      rw [map_inv,image,inv_inv]
    exact congrArg Units.val eq
  have rightT : (inc F e)ᵀ * outerInv = (inc F e)ᵀ * localInv := by
    simpa [Matrix.transpose_mul,outerInv,localInv] using congrArg Matrix.transpose right
  have first : stack outer outerInv * stack (inc F e) (inc F e)ᵀ =
      stack hlocal localInv * stack (inc F e) (inc F e)ᵀ := by
    rw [stack_mul,stack_mul,left,rightT]
  have second : stack (inc F e)ᵀ (inc F e) * stack outerInv outer =
      stack (inc F e)ᵀ (inc F e) * stack localInv hlocal := by
    rw [stack_mul,stack_mul,rightT,left]
  dsimp only
  constructor
  · rw [← Matrix.mul_assoc _ _ (slotEmbedding _),first,Matrix.mul_assoc _ (stack (inc F e) (inc F e)ᵀ),val,back]
    exact slotUnitExtension_cancel e q.2 u
  · rw [Matrix.mul_assoc,Matrix.mul_assoc,second,val,back]
    rw [← Matrix.mul_assoc (slotReadback _),← Matrix.mul_assoc]
    exact slotUnitExtension_cancel_back e q.2 u

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
