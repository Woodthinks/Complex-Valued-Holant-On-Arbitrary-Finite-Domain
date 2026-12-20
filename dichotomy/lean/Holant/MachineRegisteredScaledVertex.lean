import Holant.MachineRegisteredVertex

/-! Opposite incidence representatives may be rescaled before
specialization. Their multipliers need not be individually integral:
the product cancellation is an identity in the complex field. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle.Chart Oracle.Chart.Weyl Descent
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {K L Ω E : Type} [Field K] [Field L] [Field Ω] [Field E] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  (φ : L →+* E) (ν : Place E) (s : ∀ i,F.A.I i)
  (expect : Fin F.A.register.v → ℂ) (test : Fin F.A.register.v → Prop)

def ScaledVertexLifts : Prop :=
  ∃ gauge : Fin F.A.register.v → ℂ,
    (∏ v,gauge v) = 1 ∧ F.VertexLifts φ ν s (fun v => gauge v * expect v) test

variable {F φ ν s expect test}

theorem VertexLifts.scaled (h : F.VertexLifts φ ν s expect test) :
    F.ScaledVertexLifts φ ν s expect test := by
  refine ⟨fun _ => 1,by simp,?_⟩
  simpa only [one_mul] using h

theorem ScaledVertexLifts.product [DecidableEq L] (lifts : F.ScaledVertexLifts φ ν s expect test)
    {J : Type} {b : ℕ} (names : F.PacketNames) (N : F.A.register.Naming J d b)
    (z : Label F.A.register.G F.A.register.B) (read : ∀ i,names.matching i (z i) = s i) :
    ∃ a : ν.A, ν.A.subtype a = ∏ v,expect v ∧
      ν.reduce a = φ ((F.A.register.assemble N).line (N.encode z)) ∧
      (((F.A.register.assemble N).line (N.encode z)) ≠ 0 ↔ ∀ v,test v) := by
  obtain ⟨g,prod,localLift⟩ := lifts
  obtain ⟨a,ha,red,support⟩ := localLift.product names N z read
  rw [Finset.prod_mul_distrib,prod,one_mul] at ha
  exact ⟨a,ha,red,support⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
