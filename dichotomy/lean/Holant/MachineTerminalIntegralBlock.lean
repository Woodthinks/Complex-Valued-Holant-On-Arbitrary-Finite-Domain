import Holant.MachineTerminalIntegralFrame
import Holant.PackedTerminalJointContraction
import Holant.MachineMultiSlotSupported

/-! Contract an integral physical block in the same paired sector
frames before passing to the complex and residue fibres. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Chart.JointFrame Descent
open scoped Classical

variable {D C W Ω : Type} [Fintype D] [DecidableEq D] [Fintype C] [Fintype W] [Field Ω]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool) (ν : Place Ω)
  {A : C → Type} [∀ e,Fintype (A e)]
  (U : ∀ e,Matrix D (A e) ν.A) (V : ∀ e,Matrix (A e) D ν.A)

def integralCompressed (f : ∀ v,(I v → D) → ν.A) (v : W)
    (z : ∀ i : I v,A (edge pin v i)) : ν.A :=
  ∑ x : I v → D,
    (∏ i : I v,if dual pin v i then U (edge pin v i) (x i) (z i)
      else V (edge pin v i) (z i) (x i)) * f v x

omit [DecidableEq D] [Fintype C] [Fintype W] [(e : C) → Fintype (A e)] in
theorem integralCompressed_source (f : ∀ v,(I v → D) → ν.A) (v : W) :
    ν.A.subtype ∘ integralCompressed pin ν U V f v =
      compressActive pin (fun e => (U e).map ν.A.subtype) (fun e => (V e).map ν.A.subtype)
        (fun v x => ν.A.subtype (f v x)) v := by
  funext z
  simp only [Function.comp_apply,integralCompressed,map_sum,map_mul,map_prod,
    compressActive,Matrix.mulVec,dotProduct,Oracle.Chart.Weyl.kron,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold incidenceWrite
  cases dual pin v i <;> rfl

omit [DecidableEq D] [Fintype C] [Fintype W] [(e : C) → Fintype (A e)] in
theorem integralCompressed_residue (f : ∀ v,(I v → D) → ν.A) (v : W) :
    ν.reduce ∘ integralCompressed pin ν U V f v =
      compressActive pin (fun e => (U e).map ν.reduce) (fun e => (V e).map ν.reduce)
        (fun v x => ν.reduce (f v x)) v := by
  funext z
  simp only [Function.comp_apply,integralCompressed,map_sum,map_mul,map_prod,
    compressActive,Matrix.mulVec,dotProduct,Oracle.Chart.Weyl.kron,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold incidenceWrite
  cases dual pin v i <;> rfl

omit [DecidableEq D] [Fintype C] [Fintype W] [(e : C) → Fintype (A e)] in
/-- Every entry of the physical block and its numerical sector table
comes from one element of the same valuation ring. -/
theorem integralCompressed_along (f : ∀ v,(I v → D) → ν.A) (v : W)
    (z : ∀ i : I v,A (edge pin v i)) :
    Oracle.Chart.Transfer.Scalar ν
      (compressActive pin (fun e => (U e).map ν.A.subtype) (fun e => (V e).map ν.A.subtype)
        (fun v x => ν.A.subtype (f v x)) v z)
      (compressActive pin (fun e => (U e).map ν.reduce) (fun e => (V e).map ν.reduce)
        (fun v x => ν.reduce (f v x)) v z) := by
  refine ⟨integralCompressed pin ν U V f v z,?_,?_⟩
  · exact congrFun (integralCompressed_source pin ν U V f v) z
  · exact congrFun (integralCompressed_residue pin ν U V f v) z

omit [Fintype C] [Fintype W] in
/-- A collection of actual idempotent sector projectors gives paired
complex/residue frames and matched entries of every physical block. -/
theorem matched_sector_frames {p : ℕ} [CharP Ω p]
    (P : C → Matrix D D ℂ) (Q : C → Matrix D D Ω)
    (along : ∀ e,Along ν (P e) (Q e)) (idem : ∀ e,P e * P e = P e)
    (large : Fintype.card D < p) (f : ∀ v,(I v → D) → ν.A) :
    ∃ (U : ∀ e,Matrix D (Fin (Q e).rank) ℂ)
      (V : ∀ e,Matrix (Fin (Q e).rank) D ℂ)
      (u : ∀ e,Matrix D (Fin (Q e).rank) Ω)
      (v : ∀ e,Matrix (Fin (Q e).rank) D Ω),
      (∀ e,Along ν (U e) (u e) ∧ Along ν (V e) (v e) ∧
        U e * V e = P e ∧ V e * U e = 1 ∧ u e * v e = Q e ∧ v e * u e = 1) ∧
      ∀ w (z : ∀ i : I w,Fin (Q (edge pin w i)).rank),
        Oracle.Chart.Transfer.Scalar ν (compressActive pin U V (fun w x => ν.A.subtype (f w x)) w z)
          (compressActive pin u v (fun w x => ν.reduce (f w x)) w z) := by
  choose U V u v hU hV uv vu uv' vu' using fun e =>
    JointFrame.Along.idempotent_frame ν (along e) (idem e) ((along e).rank_eq (idem e) large).symm
  refine ⟨U,V,u,v,fun e => ⟨hU e,hV e,uv e,vu e,uv' e,vu' e⟩,?_⟩
  choose U₀ hU₀ hu₀ using hU
  choose V₀ hV₀ hv₀ using hV
  intro w z
  have h := integralCompressed_along pin ν U₀ V₀ f w z
  simpa only [hU₀,hV₀,hu₀,hv₀] using h

def pairedGauge (g : C → (Matrix D D Ω)ˣ) (w : W) (i : I w) : Matrix D D Ω :=
  if dual pin w i then ((g (edge pin w i)).inv)ᵀ else (g (edge pin w i)).val

omit [Fintype C] [Fintype W] [(e : C) → Fintype (A e)] in
/-- A physical wire gauge and the corresponding gauge of its sector
frames cancel at every incidence, including opposite wire orientations. -/
theorem compressActive_pairedGauge (g : C → (Matrix D D Ω)ˣ)
    (u : ∀ e,Matrix D (A e) Ω) (v : ∀ e,Matrix (A e) D Ω)
    (f : ∀ w,(I w → D) → Ω) (w : W) :
    compressActive pin (fun e => (g e).val * u e) (fun e => v e * (g e).inv)
        (fun w => kron (pairedGauge pin g w) *ᵥ f w) w = compressActive pin u v f w := by
  unfold compressActive
  rw [Matrix.mulVec_mulVec,kron_mul]
  congr 2
  funext i
  unfold incidenceWrite pairedGauge
  by_cases side : dual pin w i = true
  · simp only [ite_eq_left side,Matrix.transpose_mul]
    rw [Matrix.mul_assoc,← Matrix.transpose_mul,(g _).inv_val,Matrix.transpose_one,Matrix.mul_one]
  · simp only [ite_eq_right side]
    rw [Matrix.mul_assoc,(g _).inv_val,Matrix.mul_one]

omit [Fintype C] [Fintype W] in
/-- The searched sector frame is related to the matched integral
frame by an explicit reciprocal change, and the same change transports
every numerical physical block. -/
theorem matched_block_change {B : C → Type} [∀ e,Fintype (B e)]
    (g : C → (Matrix D D Ω)ˣ)
    (u : ∀ e,Matrix D (A e) Ω) (v : ∀ e,Matrix (A e) D Ω)
    (Y : ∀ e,Matrix D (B e) Ω) (Z : ∀ e,Matrix (B e) D Ω)
    (Q : C → Matrix D D Ω)
    (uv : ∀ e,u e * v e = Q e) (vu : ∀ e,v e * u e = 1)
    (yz : ∀ e,Y e * Z e = (g e).val * Q e * (g e).inv)
    (zy : ∀ e,Z e * Y e = 1)
    (f : ∀ w,(I w → D) → Ω) (w : W) :
    compressActive pin Y Z (fun w => kron (pairedGauge pin g w) *ᵥ f w) w =
      kron (activeChange pin (fun e => (g e).val * u e) (fun e => v e * (g e).inv) Y Z w) *ᵥ
        compressActive pin u v f w := by
  have h := compressActive_change pin (fun e => (g e).val * u e)
    (fun e => v e * (g e).inv) Y Z (fun e => (g e).val * Q e * (g e).inv)
    (fun e => (gauge_frame (g e).val (g e).inv (g e).inv_val (u e) (v e) (uv e) (vu e)).1)
    (fun e => (gauge_frame (g e).val (g e).inv (g e).inv_val (u e) (v e) (uv e) (vu e)).2)
    yz zy (fun w => kron (pairedGauge pin g w) *ᵥ f w) w
  rw [h,compressActive_pairedGauge]

omit [DecidableEq D] [Fintype C] [Fintype W] [(e : C) → Fintype (A e)] in
theorem compressActive_scale_input
    (Y : ∀ e,Matrix D (A e) Ω) (Z : ∀ e,Matrix (A e) D Ω)
    (f : ∀ w,(I w → D) → Ω) (c : W → Ω) (w : W) :
    compressActive pin Y Z (fun w => c w • f w) w = c w • compressActive pin Y Z f w := by
  unfold compressActive
  rw [Matrix.mulVec_smul]

omit [Fintype C] [Fintype W] in
theorem matched_block_change_scaled {B : C → Type} [∀ e,Fintype (B e)]
    (g : C → (Matrix D D Ω)ˣ)
    (u : ∀ e,Matrix D (A e) Ω) (v : ∀ e,Matrix (A e) D Ω)
    (Y : ∀ e,Matrix D (B e) Ω) (Z : ∀ e,Matrix (B e) D Ω)
    (Q : C → Matrix D D Ω)
    (uv : ∀ e,u e * v e = Q e) (vu : ∀ e,v e * u e = 1)
    (yz : ∀ e,Y e * Z e = (g e).val * Q e * (g e).inv)
    (zy : ∀ e,Z e * Y e = 1)
    (source actual : ∀ w,(I w → D) → Ω) (scale : W → Ω)
    (input : ∀ w,actual w = scale w • (kron (pairedGauge pin g w) *ᵥ source w)) (w : W) :
    compressActive pin Y Z actual w = scale w •
      (kron (activeChange pin (fun e => (g e).val * u e) (fun e => v e * (g e).inv) Y Z w) *ᵥ
        compressActive pin u v source w) := by
  have eq : actual = fun w => scale w • (kron (pairedGauge pin g w) *ᵥ source w) := funext input
  rw [eq,compressActive_scale_input,matched_block_change pin g u v Y Z Q uv vu yz zy source w]

end Holant.Channel.Filtration.Physical
