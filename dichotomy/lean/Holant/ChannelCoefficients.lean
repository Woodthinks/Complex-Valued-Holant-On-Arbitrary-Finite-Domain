import Holant.ChannelInteraction

/-!
# Coefficients on the first wire and the trace pairing

A two-wire interaction is a table of matrices on the first wire. We
retain all matrix-unit coefficients, including repetitions and zeros.
This avoids choosing an orthonormal basis in their span.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

def block (H : Op (X × Y)) (i j : Y) : Op X := Matrix.of fun a b => H (a,i) (b,j)

theorem block_ext {H K : Op (X × Y)} (h : ∀ i j, block H i j = block K i j) : H = K := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrArg (fun M : Op X => M a b) (h i j)

theorem block_star (H : Op (X × Y)) (i j : Y) : block Hᴴ i j = (block H j i)ᴴ := rfl

theorem block_add (H K : Op (X × Y)) (i j : Y) :
    block (H + K) i j = block H i j + block K i j := rfl

theorem block_sub (H K : Op (X × Y)) (i j : Y) :
    block (H - K) i j = block H i j - block K i j := rfl

theorem block_smul (c : ℂ) (H : Op (X × Y)) (i j : Y) :
    block (c • H) i j = c • block H i j := rfl

theorem block_sum [Fintype K] (H : K → Op (X × Y)) (i j : Y) :
    block (∑ k, H k) i j = ∑ k, block (H k) i j := by
  ext a b
  simp only [block, Matrix.sum_apply,Matrix.of_apply]

theorem block_tensor (A : Op X) (B : Op Y) (i j : Y) :
    block (A ⊗ₖ B) i j = B i j • A := by
  ext a b
  exact mul_comm _ _

variable [Fintype X] [Fintype Y]

theorem block_mul (H K : Op (X × Y)) (i j : Y) :
    block (H * K) i j = ∑ k, block H i k * block K k j := by
  ext a b
  simp only [block,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Fintype X] in
theorem block_left (H : Op (X × Y)) : left H = ∑ k, block H k k := by
  ext i j
  simp only [left, block, Matrix.of_apply,Matrix.sum_apply]

omit [Fintype Y] in
theorem block_right (H : Op (X × Y)) (i j : Y) :
    right H i j = trace (block H i j) := rfl

omit [Fintype X] in
theorem block_expansion [DecidableEq Y] (H : Op (X × Y)) :
    H = ∑ i, ∑ j, block H i j ⊗ₖ Matrix.single i j 1 := by
  apply block_ext
  intro k l
  simp [block_sum,block_tensor,Matrix.single_apply,ite_smul,ite_and]

theorem block_norm (H : Op (X × Y)) :
    trace (Hᴴ * H) = ∑ i, ∑ j, trace ((block H i j)ᴴ * block H i j) := by
  rw [← left_trace,block_left]
  simp only [block_mul,block_star,Matrix.trace_sum]
  exact Finset.sum_comm

def coupling (H : Op (X × Y)) := ∑ i, ∑ j, block H i j ⊗ₖ block H j i

def Commuting (H : Op (X × Y)) : Prop :=
  ∀ i j k l, block H i j * block H k l = block H k l * block H i j

variable {R : TypedReturns β} {H : Op (X × Y)}

variable [DecidableEq X] [DecidableEq Y]

theorem Interaction.adjoint (h : Interaction R τX τY H) (i j : Y) :
    (block H i j)ᴴ = block H j i := by rw [← block_star,h.hermitian]

theorem Interaction.traceless (h : Interaction R τX τY H) (i j : Y) :
    trace (block H i j) = 0 := by rw [← block_right,h.second,Matrix.zero_apply]

theorem Interaction.coupling_star (h : Interaction R τX τY H) : (coupling H)ᴴ = coupling H := by
  simp only [coupling,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,h.adjoint]
  exact Finset.sum_comm

theorem Interaction.coupling_first (h : Interaction R τX τY H) : left (coupling H) = 0 := by
  simp only [coupling,left_sum,left_tensor,h.traceless,zero_smul,Finset.sum_const_zero]

theorem Interaction.coupling_second (h : Interaction R τX τY H) : right (coupling H) = 0 := by
  simp only [coupling,right_sum,right_tensor,h.traceless,zero_smul,Finset.sum_const_zero]

end Holant.Channel.Mixing