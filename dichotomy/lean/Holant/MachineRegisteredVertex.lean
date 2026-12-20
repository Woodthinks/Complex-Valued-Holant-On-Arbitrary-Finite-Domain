import Holant.MachineFibrePacketLine
import Holant.MachineRegisteredPhysicalLines
import Holant.DescentPlace

/-! Recover the line value and its support with the same local probes.
Each physical representative and its reciprocal enter at opposite ports,
so their scalar choices disappear from the full product. -/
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

def VertexLifts : Prop :=
  ∃ A H : ∀ i,F.A.I i → Matrix (F.A.D i) (F.A.D i) E,
    (∀ i j,(A i j)ᵀ * H i j = 1) ∧
    (∀ i j,(F.A.Q i j).map φ *ᵥ flat (A i j) = flat (A i j)) ∧
    ∀ v,∃ a : ν.A, ν.A.subtype a = expect v ∧
      ν.reduce a = (φ ∘ F.A.register.g v) ⬝ᵥ
        (kron (F.A.register.actualOver A H s v) *ᵥ (φ ∘ F.A.register.f v)) ∧
      (ν.reduce a ≠ 0 ↔ test v)

variable {F φ ν s expect test}

theorem VertexLifts.product [DecidableEq L] (lifts : F.VertexLifts φ ν s expect test)
    {J : Type} {b : ℕ} (names : F.PacketNames) (N : F.A.register.Naming J d b)
    (z : Label F.A.register.G F.A.register.B) (read : ∀ i,names.matching i (z i) = s i) :
    ∃ a : ν.A, ν.A.subtype a = ∏ v,expect v ∧
      ν.reduce a = φ ((F.A.register.assemble N).line (N.encode z)) ∧
      (((F.A.register.assemble N).line (N.encode z)) ≠ 0 ↔ ∀ v,test v) := by
  obtain ⟨A,H,inv,fixed,localLift⟩ := lifts
  choose a ha hr ht using localLift
  have eq : ν.reduce (∏ v,a v) = φ ((F.A.register.assemble N).line (N.encode z)) := by
    rw [map_prod,names.line φ A H inv fixed N z,show (fun i => names.matching i (z i)) = s from funext read]
    exact Finset.prod_congr rfl fun v _ => hr v
  refine ⟨∏ v,a v,(map_prod _ _ _).trans (Finset.prod_congr rfl (fun v _ => ha v)),eq,?_⟩
  rw [← map_ne_zero φ,← eq,map_prod,Finset.prod_ne_zero_iff]
  exact ⟨fun h v => (ht v).mp (h v (Finset.mem_univ v)),fun h v _ => (ht v).mpr (h v)⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
