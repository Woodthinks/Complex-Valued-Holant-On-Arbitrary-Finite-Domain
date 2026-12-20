import Holant.ChannelFlagRegisteredChartUnits
import Holant.MachineWeylSpecialization
import Holant.MachineScanSignal
import Holant.MachineTerminalJointSpecialize

/-! The actual algebraic packet and its Weyl chart reduce through the
same valuation ring, preserving all line projectors and applicability. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.Weyl.AlgebraicChart
open Matrix Descent Chart.Transfer
open scoped Classical

variable {D I k : Type} [Fintype D] [DecidableEq D] [Fintype I] [Field k]
  {d : ℕ} {Q : I → Matrix (D × D) (D × D) ℂ}
  (A : AlgebraicChart d Q) (ν : Place k)

/-- No choice of a new residue packet is made: each returned line is
the reduction of the corresponding actual physical line. -/
theorem specialize_packet {M : Pauli.FiniteForm.Menu}
    (listed : ∀ i,pack A.U A.V A.P.val i ∈ M.values)
    (avoid : ν.Avoids (M.values ∪ M.conjugate.values))
    (entries : ∀ i x y,Q i x y ∈ ν.A)
    (cut : Cut Q) (trace : ∀ i,(Q i).trace = 1)
    (unitB : (Fintype.card A.B : k) ≠ 0) :
    ∃ R : I → Matrix (D × D) (D × D) k,
      (∀ i,Along ν (Q i) (R i)) ∧ Cut R ∧ Applicable d R := by
  obtain ⟨hu,hv,hp⟩ := A.integral_entries ν listed avoid
  let U : Matrix D A.G ν.A := fun x y => ⟨A.U x y,(hu x y).1⟩
  let V : Matrix A.G D ν.A := fun x y => ⟨A.V x y,(hv x y).1⟩
  let P : A.B → A.G → ν.A := fun b g => ⟨A.P.val b g,(hp b g).1⟩
  let W (i : I) : Matrix (D × D) (D × D) ν.A := fun x y => ⟨Q i x y,entries i x y⟩
  let R (i : I) := (W i).map ν.reduce
  have source (i : I) : (W i).map ν.A.subtype = Q i := rfl
  have along (i : I) : Along ν (Q i) (R i) := ⟨W i,source i,rfl⟩
  have normalized (i : I) : (R i).trace = 1 := by
    have h := (along i).trace_pair
    rw [trace i] at h
    exact Scalar.identify h (by simpa using Scalar.nat ν 1)
  have numericCut : Cut R := by
    refine ⟨?_,?_,?_⟩
    · intro i
      exact Images.same_value ((cut.idem i) ▸ (along i).mul (along i)) (along i)
    · intro i j different
      have zero : Along ν (0 : Matrix (D × D) (D × D) ℂ) (0 : Matrix (D × D) (D × D) k) :=
        ⟨0,by ext; simp,by ext; simp⟩
      exact Images.same_value ((cut.orth i j different) ▸ (along i).mul (along j)) zero
    · intro i zero
      have h := normalized i
      rw [zero,Matrix.trace_zero] at h
      exact zero_ne_one h
  have coords : Coordinates (fun i => (W i).map ν.A.subtype)
      (U.map ν.A.subtype) (V.map ν.A.subtype) A.P := by
    exact A.coord
  have chart := Weyl.specialize ν.A.subtype ν.A.subtype_injective ν.reduce unitB W U V P A.P
    (fun _ _ => rfl) coords
  obtain ⟨u,v,p,fit⟩ := chart
  refine ⟨R,along,numericCut,?_⟩
  exact ⟨A.G,A.B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    A.sizeG,A.sizeB,u,v,p,fit⟩

end Holant.Oracle.Chart.Weyl.AlgebraicChart
