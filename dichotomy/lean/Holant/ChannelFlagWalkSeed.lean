import Holant.ChannelFlagSurveyCover
import Holant.ClassicalToralShift

/-! A free position or a pair determined before normalization can be read in
any nonzero row of the same sector. Scalar factors do not change its ranks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Gauge Bundle Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {i j : I} {f : Config D → ℂ} {a b : ℂ}

omit [∀ i,DecidableEq (D i)] in
theorem Ready.scalar_nonzero (h : Ready (a • f)) : a ≠ 0 := by
  obtain ⟨z,hz⟩ := h.anchor
  exact left_ne_zero_of_mul (show a * f z ≠ 0 from hz)

omit [∀ i,DecidableEq (D i)] in
theorem Ready.scale_rank (h : Ready (a • f)) (s : Finset I) :
    h.ranks.rank s = (reduced f (view D s)).rank := by
  change (reduced (a • f) _).rank = _
  rw [reduced_scale,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h.scalar_nonzero
      (star_ne_zero.mpr h.scalar_nonzero)))]

omit [∀ i,DecidableEq (D i)] in
theorem Ready.scale_bond (h : Ready (a • f)) (k : Ready (b • f)) :
    h.Bond i j ↔ k.Bond i j := by
  rw [Ready.Bond,Ready.Bond,h.scale_rank,k.scale_rank]
  rfl

omit [∀ i,DecidableEq (D i)] in
theorem Ready.scale_free (h : Ready (a • f)) (k : Ready (b • f)) :
    h.Free i ↔ k.Free i := by
  simp only [Ready.Free,h.scale_bond k]

variable {X : Type} {F : ∀ i,Rot (D i)} {u : ∀ i,D i → X}

theorem Ready.turned_live (h : Ready (a • f)) (F : ∀ i,Rot (D i)) :
    ∃ x,(CutProfile.productFrame F *ᵥ f) x ≠ 0 := by
  by_contra! he
  have hv : (CutProfile.productFrame F)ᴴ * CutProfile.productFrame F = 1 := by
    rw [CutProfile.productFrame,kron_star,kron_mul]
    simp only [rot_left,kron_one]
  have zero : f = 0 := by
    rw [← Matrix.one_mulVec f,← hv,← Matrix.mulVec_mulVec,
      show CutProfile.productFrame F *ᵥ f = 0 from funext he,Matrix.mulVec_zero]
  obtain ⟨z,hz⟩ := h.anchor
  exact hz (by rw [zero,smul_zero];rfl)

namespace CutProfile
variable (T : CutProfile f F u)

theorem single_tip (h : Ready (a • f)) (hi : h.Free i) :
    ∃ x : T.U,x.val = i :=
  ⟨⟨i,mem_filter.mpr ⟨mem_univ i,(h.scale_free T.ready).mp hi⟩⟩,rfl⟩

theorem double_tip (h : Ready (a • f)) (he : h.Bond i j) :
    ∃ x : T.L,(T.first x = i ∧ T.last x = j) ∨ (T.first x = j ∧ T.last x = i) := by
  have b := (h.scale_bond T.ready).mp he
  rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne b.2.1.symm) with e|e
  · have hn : i ∉ T.ready.unpaired :=
      fun hi => (mem_filter.mp hi).2 j b
    exact ⟨⟨⟨(i,j),b,e⟩,hn⟩,.inl ⟨rfl,rfl⟩⟩
  have hn : j ∉ T.ready.unpaired :=
    fun hj => (mem_filter.mp hj).2 i b.flip
  exact ⟨⟨⟨(j,i),b.flip,e⟩,hn⟩,.inr ⟨rfl,rfl⟩⟩

end CutProfile
end Holant.Pauli.Change
