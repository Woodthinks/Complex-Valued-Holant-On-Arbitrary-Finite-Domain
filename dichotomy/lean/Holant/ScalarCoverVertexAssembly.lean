import Holant.ScalarCoverVertexGauge
import Holant.ScalarCoverVertexPair
import Holant.MachineRegisteredScaledVertex

/-! A single global choice of physical operators supplies all node
expectations, using only anchor reads and the selected forward line. -/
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
  (ν : Place Ω) (s : ∀ i,F.A.I i)
  (expect : Fin F.A.register.v → ℂ) (test : Fin F.A.register.v → Prop)

theorem vertex_assembly (names : F.PacketNames)
    (T : ∀ v,TerminalComparison B Ω v)
    (joint : globalAction B.reg.p (D:=B.reg.D) (fun v => (T v).slot) (fun v => (T v).unslot))
    (P R : ∀ e,Matrix (B.reg.D e) (B.reg.D e) Ω)
    (paired : ∀ i,P i * R i = 1)
    (measured : ∀ v j, (B.reg.p ⟨v,j⟩).2 = false →
      let i := (B.reg.p ⟨v,j⟩).1
      let _ : Fintype (F.A.register.D i) := F.A.register.df i
      let U := (T v).slot j * into B.reg.p R P v j * (T v).unslot j
      (F.A.register.Q i (s i)).map θ.toRingHom *ᵥ flat U = flat U)
    (gauge : Fin F.A.register.v → ℂ) (product : (∏ v,gauge v) = 1)
    (value : ∀ v (N : Matrix (State B.reg.p B.reg.D v) (State B.reg.p B.reg.D v) Ω),
      let f := θ.toRingHom ∘ F.A.register.f v
      let g := θ.toRingHom ∘ F.A.register.g v
      Follows f g N → g ⬝ᵥ f = 1 →
      (∀ r : Ω,kron (into B.reg.p R P v) *ᵥ (T v).registered = r • (T v).registered ↔
        N *ᵥ f = r • f) → N *ᵥ f ≠ 0 →
        ∃ a : ν.A,ν.A.subtype a = gauge v * expect v ∧
        ν.reduce a = g ⬝ᵥ (N *ᵥ f) ∧ (ν.reduce a ≠ 0 ↔ test v)) :
    F.ScaledVertexLifts θ.toRingHom ν s expect test := by
  obtain ⟨A,H,inv,slots⟩ := slots_intertwine B.reg.p (D:=B.reg.D) (fun v => (T v).slot)
    (fun v => (T v).unslot) (fun v => (T v).slot_inv) joint P R paired
  have slot (v j) : F.selectedOver A H v j = (T v).slot j * into B.reg.p R P v j * (T v).unslot j := by
    have read := slots v j
    simp only [into,Matrix.transpose_transpose] at read
    exact read
  have fixed (e) : (F.A.Q e (s e)).map θ.toRingHom *ᵥ flat (A e) = flat (A e) := by
    obtain ⟨⟨v,j⟩,h⟩ := B.reg.p.surjective ⟨e,false⟩
    have eq : (B.reg.p ⟨v,j⟩).1 = e := congrArg Sigma.fst h
    subst e
    have head : (B.reg.p ⟨v,j⟩).2 = false := congrArg (fun z : Σ _ : Fin B.reg.n,Bool => z.2) h
    have m := measured v j head
    dsimp only at m
    have localRead := slots v j
    simp only [into,head,Bool.false_eq_true,ite_false] at localRead
    simp only [into,head,Bool.false_eq_true,ite_false] at m
    rw [← localRead] at m
    exact m
  refine ⟨gauge,product,F.selected_vertex_lifts θ.toRingHom ν s _ test names A H inv fixed ?_⟩
  intro v
  exact value v _ (F.selected_test s A H inv fixed names v) (F.selected_norm v)
    (F.vertex_eigenvalue v (T v) _ _ (slot v)) (F.selected_live A H inv v)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
