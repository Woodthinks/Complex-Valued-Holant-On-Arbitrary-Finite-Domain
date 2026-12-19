import Holant.SharedMarginal
import Holant.SharedChain

/-! Real Hermitian directions and their images on a pure array. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

open Mixing

variable [DecidableEq X]

def symmetries (R : Set (Op X)) (ρ : Op X) : Submodule ℝ (Op X) where
  carrier := {M | M ∈ tangent R ∧ M.IsHermitian ∧ Commute M ρ}
  zero_mem' := ⟨(tangent R).zero_mem,by simp [Matrix.IsHermitian],Commute.zero_left _⟩
  add_mem' := by
    rintro M N ⟨hm,ha,hc⟩ ⟨hn,hb,hd⟩
    exact ⟨(tangent R).add_mem hm hn,ha.add hb,hc.add_left hd⟩
  smul_mem' := by
    rintro r M ⟨hm,ha,hc⟩
    rw [← Complex.coe_smul]
    refine ⟨(tangent R).smul_mem _ hm,?_,?_⟩
    · rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,ha.eq]
      simp
    rw [Commute,SemiconjBy,Matrix.smul_mul,Matrix.mul_smul,hc.eq]

def responseAt (A : Bundle B s X) (f : Config B → ℂ) :
    Op X →ₗ[ℝ] (Config B → ℂ) where
  toFun M := slot A M f
  map_add' M N := slot_add A f M N
  map_smul' r M := by
    simp only [RingHom.id_apply,← Complex.coe_smul,slot_scale]

variable [∀ i, DecidableEq (B i)]

def directions (R : ∀ i, Set (Op (B i))) (f : Config B → ℂ)
    (i : I) : Submodule ℝ (Config B → ℂ) :=
  (symmetries (R i) (reduced f (one B i))).map (responseAt (one B i) f)

variable {R : ∀ i, Set (Op (B i))} {f : Config B → ℂ} {i : I}

theorem directions_iff (w : Config B → ℂ) :
    w ∈ directions R f i ↔ ∃ M ∈ symmetries (R i) (reduced f (one B i)),
      slot (one B i) M f = w := Iff.rfl

theorem in_directions [DecidableEq Y] (J : Bundle B t Y) (h : i ∉ t)
    (hi : (reduced f (one B i)).PosDef)
    (hm : Matched (reduced f (J.add i h)))
    (h1 : 1 ∈ R i) (hmul : ∀ A ∈ R i, ∀ B ∈ R i, A * B ∈ R i)
    (hc : let T := reduced f (J.add i h)
          left (((1 : Op (B i)) ⊗ₖ right T) * powerAt (reduced_psd f (J.add i h)) 0) ∈ R i) :
    Shared.defect (entropyVector f) i t ∈ directions R f i := by
  obtain ⟨hp,he,ht⟩ := entropy_pair f (one B i) J (by simpa using h)
    (show insert i t = {i} ∪ t by simp) hi hm
  exact (directions_iff _).mpr
    ⟨_,⟨log_tangent_of_pos hp h1 hmul hc,log_hermitian hp.isHermitian,
      log_commute hp.posSemidef he⟩,ht.symm⟩

end Holant.Pauli.Change
