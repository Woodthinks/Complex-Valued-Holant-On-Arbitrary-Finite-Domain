import Holant.ClassicalArrayReady
import Holant.ChannelFlagIncidence

/-!
# The unitary rays of pure pairs

A factorization of the actual branch ket gives both marginals with
their common positive mass. The same incidence filters can therefore
normalize every such factor independently of the other labels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Change.Paired

open Bundle

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j)

def weight := ∑ z, Q.v z * star (Q.v z)

theorem positive : 0 < Q.weight :=
  lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => mul_star_self_nonneg _)) Q.mass.symm

theorem image :
    reduced f ((one D j).add i (by simp [Q.distinct])) = Q.weight •
      vecMulVec (fun p => Q.W p.1 p.2) (star (fun p => Q.W p.1 p.2)) := by
  let M := (one D j).add i (by simp [Q.distinct])
  let N := view D ({i,j}ᶜ)
  rw [reduced_eq f M N rfl]
  apply scalar_outer
  intro x y z
  let a := (M.split N rfl).symm ((x,y),z)
  obtain ⟨h,hz⟩ := M.read_split N rfl (x,y) z
  change (a i,a j) = (x,y) at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  change N.read a = z at hz
  change f a = _
  rw [Q.value,hx,hy]
  exact congrArg (Q.W x y * ·) (congrArg Q.v hz)

theorem first_image : reduced f (one D i) = Q.weight • (Q.W * Q.Wᴴ) := by
  rw [← Change.first (one D j) (j := i) (by simp [Q.distinct]),Q.image,left_outer]

theorem second_image : reduced f (one D j) = Q.weight • (Q.Wᴴ * Q.W)ᵀ := by
  rw [← Change.rest (one D j) (j := i) (by simp [Q.distinct]),Q.image]
  ext x y
  simp only [right,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

def filter {A : Op (D i)} {B : Op (D j)} (ha : A.PosDef) (hb : B.PosDef) :=
  powerAt ha.posSemidef (-(1/4)) * Q.W * (powerAt hb.posSemidef (-(1/4)))ᵀ

theorem proportional {A : Op (D i)} {B : Op (D j)} (ha : A.PosDef) (hb : B.PosDef)
    {a b : ℂ} (hpa : 0 < a) (hpb : 0 < b)
    (ea : reduced f (one D i) = a • A) (eb : reduced f (one D j) = b • B) :
    ∃ z : ℂ, 0 < z ∧ Q.filter ha hb * (Q.filter ha hb)ᴴ = z • 1 ∧
      (Q.filter ha hb)ᴴ * Q.filter ha hb = z • 1 := by
  apply Filtration.Positive.pure_pair ha hb Q.W (mul_pos (inv_pos.mpr hpa) Q.positive)
    (mul_pos (inv_pos.mpr hpb) Q.positive)
  · rw [mul_smul,← Q.first_image,ea,inv_smul_smul₀ hpa.ne']
  rw [mul_smul,← Q.second_image,eb,inv_smul_smul₀ hpb.ne']

end Change.Paired

end Holant.Pauli

