import Holant.ChannelFlagWalkFinite
import Holant.ClassicalToralMatch

/-! The scalar discrepancy between a map inverse and its adjoint is multiplicative
and behaves functorially for both orientations of a physical wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset Gauge Pauli Pauli.FiniteForm
open scoped Classical

open scoped ComplexOrder
namespace Map
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {A : Map ℂ X Y} {B : Map ℂ Y Z}

def Scaled (A : Map ℂ X Y) : Prop :=
  ∃ a : ℂ,a ≠ 0 ∧ A.back = (star a * a) • A.valᴴ

theorem scaled_of_pair {M : Matrix X Y ℂ} (h : Slot.Toral.Proportional M)
    (he : A.val = Mᵀ) : Scaled A := by
  obtain ⟨c,hc,hm,_⟩ := h
  let z := (Real.sqrt c.re : ℂ)
  have hn : z ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Complex.pos_iff.mp hc).1).ne'
  have hz : star z * z = c := by
    rw [show star z = z from Complex.conj_ofReal _,← sq]
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Complex.nonneg_iff.mp hc.le).1]
    exact Complex.ext rfl (Complex.nonneg_iff.mp hc.le).2
  have hu : A.valᴴ * A.val = c • (1 : Op X) := by
    rw [he,show Mᵀᴴ = Mᴴᵀ from rfl,← Matrix.transpose_mul,hm,
      Matrix.transpose_smul,Matrix.transpose_one]
  refine ⟨z⁻¹,inv_ne_zero hn,?_⟩
  rw [star_inv₀,← mul_inv,hz]
  calc
    A.back = (c⁻¹ • (A.valᴴ * A.val)) * A.back := by
      rw [hu,inv_smul_smul₀ hc.ne',Matrix.one_mul]
    _ = _ := by rw [Matrix.smul_mul,Matrix.mul_assoc,A.val_back,Matrix.mul_one]

theorem scaled_refl : Scaled (refl ℂ X) := by
  refine ⟨1,one_ne_zero,?_⟩
  change (1 : Op X) = _ • (1 : Op X)ᴴ
  rw [Matrix.conjTranspose_one,star_one,one_mul,one_smul]

theorem Scaled.isometry (h : Scaled A) :
    ∃ a : ℂ,a ≠ 0 ∧ (a • A.val)ᴴ * (a • A.val) = 1 := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,by rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Matrix.smul_mul,← e,A.back_val]⟩

theorem Scaled.comp (ha : Scaled A) (hb : Scaled B) : Scaled (B.comp A) := by
  obtain ⟨a,ha,u⟩ := ha
  obtain ⟨b,hb,v⟩ := hb
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  change A.back * B.back = _ • (B.val * A.val)ᴴ
  rw [u,v,Matrix.smul_mul,Matrix.mul_smul,Matrix.conjTranspose_mul,smul_smul,star_mul]
  congr 1
  ac_rfl

theorem Scaled.reverse (h : Scaled A) : Scaled A.inv := by
  obtain ⟨a,ha,u⟩ := h
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  change A.val = _ • A.backᴴ
  rw [u,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
    star_mul,star_star,star_inv₀,← mul_inv,inv_smul_smul₀ (mul_ne_zero (star_ne_zero.mpr ha) ha)]

theorem Scaled.dual (h : Scaled A) : Scaled A.dual := by
  obtain ⟨a,ha,e⟩ := h.reverse
  refine ⟨a,ha,?_⟩
  change A.val = _ • A.backᴴ at e
  change A.valᵀ = _ • A.backᵀᴴ
  rw [e,Matrix.transpose_smul]
  rfl

end Map

variable {J : Type} {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  {E : Edges ℂ X}

theorem walk_scaled (h : ∀ i j M,E i j M → M.Scaled) {i j}
    {A : Map ℂ (X i) (X j)} (hw : Walk E i j A) : A.Scaled := by
  induction hw with
  | one => exact Map.scaled_refl
  | step i j M e => exact h i j M e
  | reverse _ ih => exact ih.reverse
  | product _ _ ih il => exact ih.comp il

theorem paths_scaled (h : ∀ i j M,E i j M → M.Scaled) : (paths E).scaled :=
  fun _ _ e => (walk_scaled h e).isometry

end Holant.Channel.Filtration.Link
