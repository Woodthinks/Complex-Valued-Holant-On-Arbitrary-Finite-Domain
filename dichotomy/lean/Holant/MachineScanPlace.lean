import Holant.MachineScanResidue
import Holant.MachineExchangeGround

/-! Scalar and matrix expressions evaluated in the two fibres of
a place. Inverses are used only at scalars with nonzero reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Descent
open scoped Kronecker

variable {K X Y : Type} [Field K] {v : Place K}

def Scalar (v : Place K) (z : ℂ) (u : K) : Prop :=
  ∃ a : v.A, v.A.subtype a = z ∧ v.reduce a = u

def Along (v : Place K) (M : Matrix X Y ℂ) (N : Matrix X Y K) : Prop :=
  ∃ A : Matrix X Y v.A, A.map v.A.subtype = M ∧ A.map v.reduce = N

namespace Scalar
variable {z y : ℂ} {u t : K}

theorem nat (v : Place K) (n : ℕ) : Scalar v n n :=
  ⟨n,map_natCast _ _,map_natCast _ _⟩

theorem sub (h : Scalar v z u) (g : Scalar v y t) : Scalar v (z - y) (u - t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a-b,map_sub _ _ _,map_sub _ _ _⟩

theorem pow (h : Scalar v z u) (n : ℕ) : Scalar v (z ^ n) (u ^ n) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a^n,map_pow _ _ _,map_pow _ _ _⟩

theorem good (h : Scalar v z u) (hu : u ≠ 0) : Channel.Filtration.ReplayOp.Good v z := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact (v.unit_iff _).mp hu

theorem inv (h : Scalar v z u) (hu : u ≠ 0) : Scalar v z⁻¹ u⁻¹ := by
  have hz := h.good hu
  obtain ⟨a,rfl,rfl⟩ := h
  let b : v.A := ⟨(v.A.subtype a)⁻¹,(v.A.valuation_le_one_iff _).mp hz.inv.le⟩
  have hb : a * b = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ hz.ne
  refine ⟨b,rfl,?_⟩
  apply mul_left_cancel₀ hu
  rw [← map_mul,hb,map_one,mul_inv_cancel₀ hu]

theorem source_ne (h : Scalar v z u) (hu : u ≠ 0) : z ≠ 0 := (h.good hu).ne

end Scalar

namespace Along
variable {M M' : Matrix X Y ℂ} {N N' : Matrix X Y K}

theorem sub (h : Along v M N) (g : Along v M' N') : Along v (M - M') (N - N') := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a - b,by ext; simp,by ext; simp⟩

theorem mul {Z : Type} [Fintype Y] {R : Matrix Y Z ℂ} {S : Matrix Y Z K}
    (h : Along v M N) (g : Along v R S) : Along v (M * R) (N * S) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a * b,Matrix.map_mul,Matrix.map_mul⟩

theorem smul {z : ℂ} {u : K} (h : Along v M N) (g : Scalar v z u) :
    Along v (z • M) (u • N) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨b • a,by ext; simp,by ext; simp⟩

theorem sum {I : Type} [Fintype I] {A : I → Matrix X Y ℂ} {B : I → Matrix X Y K}
    (h : ∀ i, Along v (A i) (B i)) : Along v (∑ i, A i) (∑ i, B i) := by
  unfold Along at *
  choose C hc hb using h
  refine ⟨∑ i, C i,?_,?_⟩
  · simp only [← hc]; ext; simp [Matrix.sum_apply]
  · simp only [← hb]; ext; simp [Matrix.sum_apply]

end Along

end Holant.Oracle.Chart.Transfer
