import Holant.MachineRegisteredCut
import Holant.MachineWeylPermutation

/-! Distinct Weyl labels are separated by the physical packet test. The
packet has one nonzero orthogonal idempotent per ambient dimension, so
every fixed space is a line even before choosing physical generators. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart
open Matrix
open scoped Classical

namespace Cut
variable {I X k : Type} [Fintype I] [Fintype X] [Field k] {P : I → Matrix X X k}

/-- A full family of orthogonal idempotents has one-dimensional images. -/
theorem fixed_proportional (h : Cut P) (size : Fintype.card I = Fintype.card X)
    (i : I) {x y : X → k} (fx : P i *ᵥ x = x) (fy : P i *ᵥ y = y) (ny : y ≠ 0) :
    ∃ c : k,x = c • y := by
  have nz (j : I) : ∃ a b,P j a b ≠ 0 := by
    by_contra! no
    exact h.live j (Matrix.ext no)
  choose a b live using nz
  let U : Matrix X I k := Matrix.of fun t j => P j t (b j)
  let V : Matrix I X k := Matrix.of fun j t => (P j (a j) (b j))⁻¹ * P j (a j) t
  have left : V * U = 1 := by
    ext j l
    simp only [Matrix.mul_apply,U,V,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
    change (P j (a j) (b j))⁻¹ * (P j * P l) (a j) (b l) = _
    by_cases e : j = l
    · subst l
      rw [h.idem,inv_mul_cancel₀ (live j),Matrix.one_apply_eq]
    · rw [h.orth j l e,Matrix.zero_apply,mul_zero,Matrix.one_apply_ne e]
  have right : U * V = 1 := (Matrix.mul_eq_one_comm_of_card_eq I X k size).mp left
  have single (v : X → k) (f : P i *ᵥ v = v) :
      v = (V *ᵥ v) i • (fun t => U t i) := by
    have zero (j : I) (hj : j ≠ i) : (V *ᵥ v) j = 0 := by
      have z : P j *ᵥ v = 0 := by
        rw [← f,Matrix.mulVec_mulVec,h.orth j i hj,Matrix.zero_mulVec]
      change (∑ t,(P j (a j) (b j))⁻¹ * P j (a j) t * v t) = 0
      simp only [mul_assoc,← Finset.mul_sum]
      change (P j (a j) (b j))⁻¹ * (P j *ᵥ v) (a j) = 0
      rw [z,Pi.zero_apply,mul_zero]
    have full : U *ᵥ (V *ᵥ v) = v := by rw [Matrix.mulVec_mulVec,right,Matrix.one_mulVec]
    funext t
    refine (congrFun full t).symm.trans ?_
    change (∑ j,U t j * (V *ᵥ v) j) = (V *ᵥ v) i * U t i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),mul_comm]
    intro j _ hj
    rw [zero j hj,mul_zero]
  have cy : (V *ᵥ y) i ≠ 0 := by
    intro z
    exact ny ((single y fy).trans (by rw [z,zero_smul]))
  refine ⟨(V *ᵥ x) i * ((V *ᵥ y) i)⁻¹,?_⟩
  calc
    x = (V *ᵥ x) i • (fun t => U t i) := single x fx
    _ = ((V *ᵥ x) i * ((V *ᵥ y) i)⁻¹) • ((V *ᵥ y) i • (fun t => U t i)) := by
      rw [smul_smul,mul_assoc,inv_mul_cancel₀ cy,mul_one]
    _ = _ := congrArg (((V *ᵥ x) i * ((V *ᵥ y) i)⁻¹) • ·) (single y fy).symm

end Cut

namespace Weyl
open Quadratic

variable {I G B D k : Type} [Field k] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype B] [AddCommGroup B] [Fintype I]
  {Q : I → Matrix (D × D) (D × D) k} {U : Matrix D G k} {V : Matrix G D k}
  {P : Characters G B k}

/-- Match the searched table to the original packet order without
requiring a choice of vectors in any projector's range. -/
theorem Coordinates.packetMatching (h : Coordinates Q U V P)
    (hb : (Fintype.card B : k) ≠ 0) (up : Fintype.card B ≤ Fintype.card D)
    (size : Fintype.card I = Fintype.card D ^ 2) (cut : Cut Q) :
    ∃ σ : G × B ≃ I,∀ z,Q (σ z) *ᵥ flat (op P U V z) = flat (op P U V z) := by
  have picked (z : G × B) : ∃ i,Q i *ᵥ flat (op P U V z) = flat (op P U V z) := h.line z.1 z.2
  choose σ fixed using picked
  have same := h.both hb up
  have inj : Function.Injective σ := by
    intro z w eq
    have right := fixed w
    rw [← eq] at right
    have nz : flat (op P U V w) ≠ 0 :=
      fun zero => h.nonzero w (Matrix.ext fun i j => congrFun zero (i,j))
    obtain ⟨c,e⟩ := cut.fixed_proportional (by rw [size,pow_two,Fintype.card_prod])
      (σ z) (fixed z) right nz
    exact distinct (P := P) (c := c) h.inverse hb same (Matrix.ext fun i j => congrFun e (i,j))
  have bij := (Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨inj,by rw [Fintype.card_prod,← same,h.card,size,pow_two]⟩
  exact ⟨Equiv.ofBijective σ bij,fixed⟩

end Weyl
end Holant.Oracle.Chart

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)

def SmallDual : Prop :=
  ∀ i : Fin F.A.n,Fintype.card (F.A.table i).tag.2.T ≤ Fintype.card (F.A.D i)

structure PacketNames where
  matching : ∀ i,F.A.register.G i × F.A.register.B i ≃ F.A.I i
  fixed : ∀ i z,F.A.Q i (matching i z) *ᵥ flat
      (op (F.A.table i).P (F.A.table i).U (F.A.table i).V z) =
    flat (op (F.A.table i).P (F.A.table i).U (F.A.table i).V z)

theorem packetNames (small : F.SmallDual) : Nonempty F.PacketNames := by
  have found (i : Fin F.A.n) :
      ∃ σ : F.A.register.G i × F.A.register.B i ≃ F.A.I i,
        ∀ z,F.A.Q i (σ z) *ᵥ flat (op (F.A.table i).P (F.A.table i).U (F.A.table i).V z) =
          flat (op (F.A.table i).P (F.A.table i).U (F.A.table i).V z) := by
    let _ : Nonempty (F.A.D i) := B.reg.dn i
    let _ : Fintype (F.A.I i) := B.reg.tags i
    exact Coordinates.packetMatching (U := (F.A.table i).U) (V := (F.A.table i).V)
      (P := (F.A.table i).P) (Q := F.A.Q i) (F.A.fits i) (F.A.register.hB i) (small i)
      (F.valid.size i) (F.packet_cut i)
  choose matching fixed using found
  exact ⟨⟨matching,fixed⟩⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
