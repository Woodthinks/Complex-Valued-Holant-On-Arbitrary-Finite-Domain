import Holant.ScalarCoverProbeOuter
import Holant.MachineWeylLocatedOpposite
import Holant.MachineRegisteredFaceMove

/-! A physical register line admits integral representatives with reciprocal
edge scales. The zero-support complement carries the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Descent Pauli Channel Gauge
open scoped Classical

variable {L D E : Type} [Field L] {ν : Place L}

structure LetterLift (ν : Place L) (D : Type) where
  U : Matrix D D ν.A
  V : Matrix D D ν.A
  c : ℂˣ

namespace LetterLift
def Represents (h : LetterLift ν D) (M : Channel.Op D) : Prop :=
  h.U.map ν.A.subtype = h.c.val • M ∧ h.V.map ν.A.subtype = h.c.inv • Mᴴ

def localOp (h : LetterLift ν D) (b : Bool) (e : E ≃ D) : Matrix E E ν.A :=
  (if b then h.Vᵀ else h.U).submatrix e e

def scale (h : LetterLift ν D) (b : Bool) : ℂˣ := if b then h.c⁻¹ else h.c

theorem Represents.local_up {h : LetterLift ν D} {M : Channel.Op D} (good : h.Represents M)
    (b : Bool) (e : E ≃ D) :
    (h.localOp b e).map ν.A.subtype =
      (h.scale b).val • Pauli.Sites.Selection.faceMove b e M := by
  cases b
  · ext i j
    exact congrArg (fun T : Channel.Op D => T (e i) (e j)) good.1
  · ext i j
    exact congrArg (fun T : Channel.Op D => T (e j) (e i)) good.2

variable [Fintype D] [DecidableEq D]
def idle (ν : Place L) (D : Type) [DecidableEq D] : LetterLift ν D := ⟨1,1,1⟩

omit [Fintype D] in
theorem idle_represents : (idle ν D).Represents 1 := by simp [idle,Represents]

theorem Represents.inverse {h : LetterLift ν D} {M : Channel.Op D}
    (good : h.Represents M) (iso : Mᴴ * M = 1) : h.V * h.U = 1 := by
  suffices e : (h.V * h.U).map ν.A.subtype = (1 : Matrix D D ν.A).map ν.A.subtype by
    apply Matrix.ext
    intro i j
    exact ν.A.subtype_injective (congrArg (fun T : Channel.Op D => T i j) e)
  rw [Matrix.map_mul,good.1,good.2,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,h.c.inv_val,one_smul,iso]
  simp

omit [DecidableEq D] in
theorem paired_fixed {O : Matrix (D × D) (D × D) ν.A} {U V : Matrix D D ν.A}
    {w : ν.A} (pair : O = w • pairedOuter U Vᵀ) (tr : trace O = 1) :
    O.map ν.reduce *ᵥ flat (U.map ν.reduce) = flat (U.map ν.reduce) := by
  have mass : trace (O.map ν.reduce) = 1 := by
    have ht : ν.reduce (trace O) = trace (O.map ν.reduce) := by
      rw [Matrix.trace,map_sum]
      rfl
    rw [← ht,tr,map_one]
  let f := flat (U.map ν.reduce)
  suffices e : O.map ν.reduce *ᵥ f = trace (O.map ν.reduce) • f by
    rw [mass,one_smul] at e
    exact e
  rw [pair,probeOuter_map]
  ext i
  rw [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f,pairedOuter,Matrix.vecMulVec_apply,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [mul_comm,mul_left_comm]

theorem exists_of_projective [Nonempty D] {G : Type} [Fintype G] [AddCommGroup G]
    (T : Projective D G) (W : Rot D) (i : G) (O : Matrix (D × D) (D × D) ν.A)
    (eq : O.map ν.A.subtype = T.changed W.val W.valᴴ i)
    (hp : (Fintype.card D : L) ≠ 0) :
    ∃ h : LetterLift ν D,h.Represents (W.val * T.U i * W.valᴴ) ∧
      O.map ν.reduce *ᵥ flat (h.U.map ν.reduce) = flat (h.U.map ν.reduce) := by
  have norm : trace O = 1 := by
    apply ν.A.subtype_injective
    have tr : ν.A.subtype (trace O) = trace (O.map ν.A.subtype) := by
      rw [Matrix.trace,map_sum]
      rfl
    rw [tr,eq,T.changed_trace (rot_left W),map_one]
  have unit : IsUnit (Fintype.card D : ν.A) := by
    rw [ν.A.valuation_eq_one_iff,← ν.unit_iff,map_natCast]
    exact hp
  let w := unit.unit⁻¹
  have hw : ν.A.subtype w.val = (Fintype.card D : ℂ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_natCast ν.A.subtype,← map_mul,
      show w.val * (Fintype.card D : ν.A) = 1 from unit.unit.inv_val,map_one]
  rw [T.changed_outer,← hw] at eq
  let X := W.val * T.U i * W.valᴴ
  obtain ⟨U,V,c,hU,hV,pair⟩ := probeOuter_split (ν:=ν) O X Xᴴ w eq norm
  exact ⟨⟨U,V,c⟩,⟨hU,hV⟩,paired_fixed (ν:=ν) pair norm⟩

end LetterLift
end Holant.Oracle.Chart.Weyl
