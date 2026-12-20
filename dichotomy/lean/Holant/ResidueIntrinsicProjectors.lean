import Holant.ResidueIntrinsicComplete
import Holant.MachineRegisteredSeedGauge

/-! Every detected projector and every factor witnessing its transport
come from the same numerical row. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open Matrix Channel Bundle Oracle.Chart
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {f : Config D → ℂ} {h : Ready f} {j : I} {s : Finset I}
  {x : Config D → K}
open Oracle.Chart.Intrinsic
variable {J : I → Type} [∀ i,Fintype (J i)]
  {L : Letters D J K h.Free} {y : Config D → K}

namespace Recovery
variable (R : Recovery h L x y)
include R

theorem line_words (fj : h.Free j) : Seed.LineWords x j h.Free := by
  intro dim s min A seen
  have c := (R.minimal fj dim).mp min
  obtain ⟨B,out,entries,eq⟩ := R.complete c ((R.detected fj A).mp seen)
  exact ⟨B,out,fun _ hi => (R.detected (c.unpaired hi) _).mpr (entries _ hi),eq⟩

theorem faithful_letters : Seed.Faithful x h.Free :=
  fun _ fj A eq => R.faithful fj A eq

theorem units : Seed.InvertibleLetters x h.Free :=
  fun _ fj _ det => L.inverse_exists ((R.detected fj _).mp det)

theorem projected (fj : h.Free j) (P : Matrix (D j × D j) (D j × D j) K) :
    Seed.Projected x j h.Free P ↔
      ∃ a,Seed.projector (L.U j a) (L.V j a) = P := by
  constructor
  · rintro ⟨A,V,seen,inverse,rfl⟩
    obtain ⟨a,c,nz,rfl⟩ := (R.detected fj A).mp seen
    have inv : (c⁻¹ • L.V j a) * (c • L.U j a) = 1 := by
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ nz,one_smul,L.inverse]
    have e := left_inv_eq_right_inv inverse (mul_eq_one_comm.mp inv)
    exact ⟨a,by rw [e,Seed.projector_scale _ _ nz]⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,_,(R.detected fj _).mpr (L.member j a),L.inverse j a,rfl⟩

theorem packets {m : ℕ} (size : ∀ i,h.Free i → Fintype.card (J i) ≤ m) :
    Seed.Packets x h.Free m := by
  intro i fi
  exact ⟨J i,inferInstance,size i fi,fun a => Seed.projector (L.U i a) (L.V i a),R.projected fi⟩

end Recovery

end Holant.Pauli.Change.Ready
