import Holant.MachineFibrePacketMatching
import Holant.MachineRegisteredFixedDescent
import Holant.MachineWiringPhysical

/-! Move a computed line to a common coefficient field and evaluate it
with the actual packet representatives. A change of scale at a wire is
cancelled by the reciprocal change at its opposite endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

namespace Register

variable {L E : Type} [Field L] [Field E] (R : Register L) (φ : L →+* E)

abbrev OperatorsOver (E : Type) := ∀ a j, Matrix (Port R.p R.D a j) (Port R.p R.D a j) E

def sampleAlong (M : R.OperatorsOver E) : E :=
  ∏ a,(φ ∘ R.g a) ⬝ᵥ (kron (M a) *ᵥ (φ ∘ R.f a))

theorem map_sample (M : R.Operators) :
    φ (R.sample M) = R.sampleAlong φ (fun a j => (M a j).map φ) := by
  simp only [sample,sampleAlong,kron,dotProduct,Matrix.mulVec,Matrix.of_apply,
    map_prod,map_sum,map_mul,Matrix.map_apply,Function.comp_apply]

theorem sampleAlong_rescaled {M T : R.OperatorsOver E} (u : Fin R.n → Bool → E)
    (h : ∀ e,u e true * u e false = 1)
    (s : ∀ a j,M a j = u (R.p ⟨a,j⟩).1 (R.p ⟨a,j⟩).2 • T a j) :
    R.sampleAlong φ M = R.sampleAlong φ T := by
  have cancel : (∏ a,∏ j,u (R.p ⟨a,j⟩).1 (R.p ⟨a,j⟩).2) = 1 := by
    have e := R.p.prod_comp (fun i => u i.1 i.2)
    rw [Fintype.prod_sigma,Fintype.prod_sigma] at e
    rw [e]
    exact Finset.prod_eq_one fun i _ => by rw [Fintype.prod_bool,h]
  have eq (a : Fin R.v) : kron (M a) =
      (∏ j,u (R.p ⟨a,j⟩).1 (R.p ⟨a,j⟩).2) • kron (T a) := by
    ext i l
    simp only [kron,Matrix.of_apply,s,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp only [sampleAlong,eq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    Finset.prod_mul_distrib,cancel,one_mul]

variable {I : Fin R.n → Type}
  (A H : ∀ i,I i → Matrix (R.D i) (R.D i) E)

def actualOver (s : ∀ i,I i) : R.OperatorsOver E := fun a j =>
  let e := R.p ⟨a,j⟩
  if e.2 then H e.1 (s e.1) else A e.1 (s e.1)

theorem physicalAlong {z : Label R.G R.B} {s : ∀ i,I i} {u : Fin R.n → E}
    (scales : ∀ i,u i ≠ 0 ∧
      (op (R.P i) (R.U i) (R.V i) (z i)).map φ = u i • A i (s i) ∧
      (partner (R.P i) (R.U i) (R.V i) (z i)).map φ = (u i)⁻¹ • H i (s i)) :
    φ (R.sample (R.observables z)) = R.sampleAlong φ (R.actualOver A H s) := by
  rw [R.map_sample]
  apply R.sampleAlong_rescaled φ (fun i t => if t then (u i)⁻¹ else u i)
  · exact fun i => inv_mul_cancel₀ (scales i).1
  intro a j
  simp only [observables,actualOver,out,into,shift,frequency]
  split
  · exact (scales _).2.2
  · exact (scales _).2.1

end Register

namespace Fibre.Placed.PacketNames

variable {K L Ω E : Type} [Field K] [Field L] [Field Ω] [Field E] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} {F : Placed c θ hp}
  (names : F.PacketNames) (φ : L →+* E)
  (A H : ∀ i,F.A.I i → Matrix (F.A.D i) (F.A.D i) E)
  (inv : ∀ i j,(A i j)ᵀ * H i j = 1)
  (fixed : ∀ i j,(F.A.Q i j).map φ *ᵥ flat (A i j) = flat (A i j))

include inv fixed in
theorem scales (i : Fin F.A.n) (z : F.A.register.G i × F.A.register.B i) :
    ∃ u : E,u ≠ 0 ∧
      (op (F.A.table i).P (F.A.table i).U (F.A.table i).V z).map φ =
        u • A i (names.matching i z) ∧
      (partner (F.A.table i).P (F.A.table i).U (F.A.table i).V z).map φ =
        u⁻¹ • H i (names.matching i z) := by
  let _ : Nonempty (F.A.D i) := B.reg.dn i
  let _ : Fintype (F.A.I i) := B.reg.tags i
  let j := names.matching i z
  let M := op (F.A.table i).P (F.A.table i).U (F.A.table i).V z
  let N := partner (F.A.table i).P (F.A.table i).U (F.A.table i).V z
  have dual : (M.map φ)ᵀ * N.map φ = 1 := by
    have pair : Mᵀ * N = 1 := paired (P := (F.A.table i).P)
      (U := (F.A.table i).U) (V := (F.A.table i).V) (F.A.fits i).forward (F.A.fits i).inverse z
    change (Mᵀ).map φ * N.map φ = 1
    rw [← Matrix.map_mul,pair,Matrix.map_one] <;> simp
  have nonzero : flat (A i j) ≠ 0 := by
    intro dead
    have zero : A i j = 0 := Matrix.ext fun x y => congrFun dead (x,y)
    have eq := inv i j
    rw [zero,Matrix.transpose_zero,Matrix.zero_mul] at eq
    exact zero_ne_one eq
  have cut : Cut (fun j => (F.A.Q i j).map φ) := Cut.mapped φ (F.packet_cut i)
  have size : Fintype.card (F.A.I i) = Fintype.card (F.A.D i × F.A.D i) := by
    rw [Fintype.card_prod,← pow_two]
    exact F.valid.size i
  obtain ⟨u,eq⟩ := cut.fixed_proportional size j
    (fixed_map φ (F.A.Q i j) M (names.fixed i z)) (fixed i j) nonzero
  have read : M.map φ = u • A i j := Matrix.ext fun x y => congrFun eq (x,y)
  have unit : u ≠ 0 := by
    intro zero
    rw [read,zero,zero_smul,Matrix.transpose_zero,Matrix.zero_mul] at dual
    exact zero_ne_one dual
  exact ⟨u,unit,read,dual_scalar (inv i j) dual unit read⟩

include inv fixed in
/-- The encoded register row is the product of the physical expectations
over the chosen coefficient embedding. -/
theorem line [DecidableEq L] {J : Type} {b : ℕ} (N : F.A.register.Naming J d b)
    (z : Label F.A.register.G F.A.register.B) :
    φ ((F.A.register.assemble N).line (N.encode z)) =
      F.A.register.sampleAlong φ (F.A.register.actualOver A H (fun i => names.matching i (z i))) := by
  choose u hu using fun i => names.scales φ A H inv fixed i (z i)
  rw [F.A.register.line]
  exact F.A.register.physicalAlong φ A H (u := u) hu

end Fibre.Placed.PacketNames
end Holant.Quadratic.Mixed.WeylNetwork
