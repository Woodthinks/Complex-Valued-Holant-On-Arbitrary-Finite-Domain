import Holant.MachineRegisteredVertex

/-! The selected wire may use any paired representatives. Extend
them to the remaining packet labels in the supplied physical frame. -/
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
  (φ : L →+* E) (ν : Place E) (s : ∀ i,F.A.I i)
  (expect : Fin F.A.register.v → ℂ) (test : Fin F.A.register.v → Prop)


abbrev selectedOver (A H : ∀ i,Matrix (F.A.D i) (F.A.D i) E) :
    F.A.register.OperatorsOver E := fun v j =>
  let e := F.A.register.p ⟨v,j⟩
  if e.2 then H e.1 else A e.1

theorem packetRepresentatives (names : F.PacketNames) (i : Fin F.A.n) (j : F.A.I i) :
    ∃ A H : Matrix (F.A.D i) (F.A.D i) E,
      Aᵀ * H = 1 ∧ (F.A.Q i j).map φ *ᵥ flat A = flat A := by
  obtain ⟨z,rfl⟩ := (names.matching i).surjective j
  let M := op (F.A.table i).P (F.A.table i).U (F.A.table i).V z
  let N := partner (F.A.table i).P (F.A.table i).U (F.A.table i).V z
  refine ⟨M.map φ,N.map φ,?_,fixed_map φ _ M (names.fixed i z)⟩
  have pair : Mᵀ * N = 1 := paired (P := (F.A.table i).P)
    (U := (F.A.table i).U) (V := (F.A.table i).V) (F.A.fits i).forward (F.A.fits i).inverse z
  change (Mᵀ).map φ * N.map φ = 1
  rw [← Matrix.map_mul,pair,Matrix.map_one] <;> simp

theorem selected_vertex_lifts (names : F.PacketNames)
    (A H : ∀ i,Matrix (F.A.D i) (F.A.D i) E)
    (inv : ∀ i,(A i)ᵀ * H i = 1)
    (fixed : ∀ i,(F.A.Q i (s i)).map φ *ᵥ flat (A i) = flat (A i))
    (values : ∀ v,∃ a : ν.A,ν.A.subtype a = expect v ∧
      ν.reduce a = (φ ∘ F.A.register.g v) ⬝ᵥ
        (kron (F.selectedOver A H v) *ᵥ (φ ∘ F.A.register.f v)) ∧
      (ν.reduce a ≠ 0 ↔ test v)) :
    F.VertexLifts φ ν s expect test := by
  choose U V back named using F.packetRepresentatives φ names
  let M := fun i j => if j = s i then A i else U i j
  let N := fun i j => if j = s i then H i else V i j
  refine ⟨M,N,?_,?_,?_⟩
  · intro i j
    by_cases eq : j = s i
    · simpa only [M,N,ite_eq_left eq] using inv i
    · simpa only [M,N,ite_eq_right eq] using back i j
  · intro i j
    by_cases eq : j = s i
    · subst j
      simpa only [M,ite_eq_left rfl] using fixed i
    · simpa only [M,ite_eq_right eq] using named i j
  · have actual : F.A.register.actualOver M N s = F.selectedOver A H := by
      funext u j
      simp only [Register.actualOver,selectedOver,M,N,ite_eq_left rfl]
    rw [actual]
    exact values

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
