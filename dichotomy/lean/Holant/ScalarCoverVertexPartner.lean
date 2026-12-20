import Holant.ScalarCoverVertexSelected

/-! A selected physical representative also determines the line on
the opposite endpoint, by the rank-one packet cut. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle.Chart Oracle.Chart.Weyl Descent
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {K L Ω E : Type} [Field K] [Field L] [Field Ω] [Field E] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  (φ : L →+* E)

theorem selected_partner (names : F.PacketNames) (i : Fin F.A.n) (j : F.A.I i)
    (A H : Matrix (F.A.D i) (F.A.D i) E) (undo : Aᵀ * H = 1)
    (chosen : (F.A.Q i j).map φ *ᵥ flat A = flat A) :
    ∃ l, (opposite (F.A.Q i) l).map φ *ᵥ flat H = flat H := by
  let _ : Nonempty (F.A.D i) := B.reg.dn i
  let _ : Fintype (F.A.I i) := B.reg.tags i
  obtain ⟨z,rfl⟩ := (names.matching i).surjective j
  let M := op (F.A.table i).P (F.A.table i).U (F.A.table i).V z
  let N := partner (F.A.table i).P (F.A.table i).U (F.A.table i).V z
  have pair : Mᵀ * N = 1 := paired (P := (F.A.table i).P)
    (U := (F.A.table i).U) (V := (F.A.table i).V) (F.A.fits i).forward (F.A.fits i).inverse z
  have dual : (M.map φ)ᵀ * N.map φ = 1 := by
    change (Mᵀ).map φ * N.map φ = 1
    rw [← Matrix.map_mul,pair,Matrix.map_one] <;> simp
  have nz : flat A ≠ 0 := by
    intro dead
    have zero : A = 0 := Matrix.ext fun x y => congrFun dead (x,y)
    rw [zero,Matrix.transpose_zero,Matrix.zero_mul] at undo
    exact zero_ne_one undo
  have cut : Cut (fun j => (F.A.Q i j).map φ) := Cut.mapped φ (F.packet_cut i)
  have size : Fintype.card (F.A.I i) = Fintype.card (F.A.D i × F.A.D i) := by
    rw [Fintype.card_prod,← pow_two]
    exact F.valid.size i
  obtain ⟨u,eq⟩ := cut.fixed_proportional size _
    (fixed_map φ _ M (names.fixed i z)) chosen nz
  have read : M.map φ = u • A := Matrix.ext fun x y => congrFun eq (x,y)
  have unit : u ≠ 0 := by
    intro zero
    rw [read,zero,zero_smul,Matrix.transpose_zero,Matrix.zero_mul] at dual
    exact zero_ne_one dual
  have partnerEq := dual_scalar undo dual unit read
  let _ : AddCommGroup (F.A.register.B i) := F.A.register.bg i
  obtain ⟨l,hl⟩ := (F.A.fits i).opposite.line z.1 (-z.2)
  have scaled : flat (N.map φ) = u⁻¹ • flat H := by rw [partnerEq]; rfl
  have alt := fixed_map φ (opposite (F.A.Q i) l) N hl
  rw [scaled,Matrix.mulVec_smul] at alt
  exact ⟨l,smul_right_injective _ (inv_ne_zero unit) alt⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
