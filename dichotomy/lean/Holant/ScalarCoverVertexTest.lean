import Holant.ScalarCoverVertexPartner

/-! The actual measured tensor is tested by the registered source,
with its normalized covector and its action nonzero. -/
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
  (s : ∀ i,F.A.I i)
  (A H : ∀ i,Matrix (F.A.D i) (F.A.D i) Ω)
  (inv : ∀ i,(A i)ᵀ * H i = 1)
  (fixed : ∀ i,(F.A.Q i (s i)).map θ.toRingHom *ᵥ flat (A i) = flat (A i))

include inv fixed in
theorem selected_test (names : F.PacketNames) (v : Fin F.A.register.v) :
    Follows (θ.toRingHom ∘ F.A.register.f v) (θ.toRingHom ∘ F.A.register.g v)
      (kron (F.selectedOver A H v)) := by
  have test := F.valid.tested v
  rw [← F.src.resolution_map θ v] at test
  have commutes (u : State F.src.p F.src.D v → K) :
      θ.toRingHom ∘ (algebraMap K L ∘ u) = algebraMap K Ω ∘ u :=
    funext fun _ => θ.commutes _
  change Follows (θ.toRingHom ∘ (algebraMap K L ∘ F.src.f v))
    (θ.toRingHom ∘ (algebraMap K L ∘ F.src.g v)) _
  rw [commutes,commutes]
  refine test _ fun j => ?_
  let i := (F.A.register.p ⟨v,j⟩).1
  let Q := F.A.register.Q i
  have orient (b : Bool) :
      ∃ z, ((if b then opposite Q else Q) z).map θ.toRingHom *ᵥ
        flat (if b then H i else A i) = flat (if b then H i else A i) := by
    cases b
    · exact ⟨s i,fixed i⟩
    · exact F.selected_partner θ.toRingHom names i (s i) (A i) (H i) (inv i) (fixed i)
  exact orient (F.A.register.p ⟨v,j⟩).2

theorem selected_norm (v : Fin F.A.register.v) :
    (θ.toRingHom ∘ F.A.register.g v) ⬝ᵥ (θ.toRingHom ∘ F.A.register.f v) = 1 := by
  rw [← Follows.read,F.A.register.norm,map_one]

include inv in
theorem selected_live (v : Fin F.A.register.v) :
    kron (F.selectedOver A H v) *ᵥ (θ.toRingHom ∘ F.A.register.f v) ≠ 0 := by
  let N := F.selectedOver (fun i => (H i)ᵀ) (fun i => (A i)ᵀ) v
  have undo (j) : N j * F.selectedOver A H v j = 1 := by
    let i := (F.A.register.p ⟨v,j⟩).1
    let _ : Fintype (F.A.D i) := F.A.df i
    let _ : DecidableEq (F.A.D i) := F.A.de i
    have orient (b : Bool) :
        (if b then (A i)ᵀ else (H i)ᵀ) * (if b then H i else A i) = 1 := by
      cases b
      · have ht := congrArg Matrix.transpose (inv i)
        rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at ht
        exact ht
      · exact inv i
    exact orient (F.A.register.p ⟨v,j⟩).2
  have inverse : kron N * kron (F.selectedOver A H v) = 1 := by
    rw [kron_mul,funext undo,kron_one]
  intro dead
  have z := congrArg (fun f => kron N *ᵥ f) dead
  rw [Matrix.mulVec_mulVec,inverse,Matrix.one_mulVec,Matrix.mulVec_zero] at z
  have nz := F.selected_norm v
  rw [z,dotProduct_zero] at nz
  exact zero_ne_one nz

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
