import Holant.ChannelCrossing
import Holant.ChannelSynchronized

/-!
# The direct-sum obstruction

The left bimodule rule for the channel becomes a wire interchange rule
after reshuffling. Distinct matched sectors therefore have zero transition
amplitudes. At a single sufficiently large length all diagonal sectors
are invertible, and the chosen transient one has nonproduct Gram.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Corners Filter Topology

variable [Fintype X] [DecidableEq X]

theorem shuffle_input (P : Op X) (M : Op (X × X)) :
    shuffle (M * (P ⊗ₖ (1 : Op X))) = shuffle M * ((1 : Op X) ⊗ₖ P) := by
  ext ⟨a,c⟩ ⟨b,d⟩
  simp [shuffle,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem shuffle_output (P : Op X) (M : Op (X × X)) :
    shuffle ((P ⊗ₖ (1 : Op X)) * M) = (P ⊗ₖ (1 : Op X)) * shuffle M := by
  ext ⟨a,c⟩ ⟨b,d⟩
  simp [shuffle,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

variable [Fintype Y] [DecidableEq Y] [Fintype K] {V : K → Matrix X Y ℂ}
variable {h : Supported V} {L : Labels} {u : Mixing.Tag β X}

theorem channel_commute (h : Supported V) {P : Op X} (hp : P ∈ fixed h) (n : ℕ) :
    matrixAt pack (linear V ^ n) * (P ⊗ₖ (1 : Op X)) =
      (P ⊗ₖ (1 : Op X)) * matrixAt pack (linear V ^ n) := by
  have hx (B : Op X) : (P ⊗ₖ (1 : Op X)) *ᵥ pack B = pack (P * B) := by
    simpa only [paired,conjTranspose_one,transpose_one,Matrix.mul_one] using
      paired_action P (1 : Op X) B
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨B,rfl⟩ := pack.surjective v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hx,matrixAt_apply,matrixAt_apply,hx,
    linear_power,linear_power,power_left h hp]

theorem interchange (h : Supported V) {P : Op X} (hp : P ∈ fixed h) (n : ℕ) :
    rearrange (linear V ^ n) * ((1 : Op X) ⊗ₖ P) =
      (P ⊗ₖ (1 : Op X)) * rearrange (linear V ^ n) := by
  rw [← shuffle_matrixAt,← shuffle_input,← shuffle_output,channel_commute h hp]

variable (C : Chart (fixed h) (sigma V) L)

theorem zero_between {i j : L.Index} (hne : i ≠ j) (n : ℕ) :
    C.pair i * rearrange (linear V ^ n) * C.pair j = 0 := by
  have hr : ((1 : Op X) ⊗ₖ C.central j) * C.pair j = C.pair j := by
    rw [Chart.pair,← Matrix.mul_kronecker_mul,Matrix.one_mul,(C.central_projection j).idem]
  have hl : C.pair i * (C.central j ⊗ₖ (1 : Op X)) = 0 := by
    rw [Chart.pair,← Matrix.mul_kronecker_mul,C.central_disjoint hne,Matrix.zero_kronecker]
  rw [← hr,← Matrix.mul_assoc,Matrix.mul_assoc (C.pair i),interchange h (C.central_mem j),
    ← Matrix.mul_assoc,hl,Matrix.zero_mul,Matrix.zero_mul]

def chosen (n : ℕ) := C.equalLabels * rearrange (linear V ^ n) * C.equalLabels

theorem chosen_eq (n : ℕ) :
    chosen C n = simultaneous C.blockBasis (fun i => C.blockTransfer i n) := by
  rw [chosen,Chart.equalLabels,Matrix.sum_mul,Matrix.sum_mul,simultaneous]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Chart.blockTransfer,← selected_eq,C.block_space,selectedTransfer,expand,
      shuffle_matrixAt,Matrix.conjTranspose_kronecker,C.central_star]
    rfl
  · intro j _ hji
    exact zero_between C hji.symm n

theorem synchronized_eventually :
    ∀ᶠ n in atTop, Synchronized C.central C.blockBasis
      (fun i => C.blockTransfer i n) (chosen C n) := by
  have ht := eventually_all.mpr C.spectator_eventually_positive
  filter_upwards [ht] with n hn
  refine ⟨central_resolution C,C.block_isometry,C.block_space,fun i => ?_,fun i => ?_,chosen_eq C n⟩
  · rw [C.block_swap]
    exact swapExtend_invertible (hn i).isUnit
  · rw [C.block_swap,Matrix.IsHermitian,swapExtend_star,(hn i).isHermitian.eq]

def Obstruction (R : Submonoid (Op (X × X))) (F : I → Op X) : Prop :=
  ∃ (B : I → Type) (_ : ∀ i, Fintype (B i)) (_ : ∀ i, DecidableEq (B i))
    (A : ∀ i, Matrix X (B i) ℂ) (V : ∀ i, Op (B i × B i)) (U : Op (X × X)),
    Synchronized F A V U ∧ Admitted R (control F F) U ∧ ∃ i, GramObstruction (V i)

variable (d : Loop Γ a u V)

include d

theorem Loop.chosen_mem (n : ℕ) : chosen C n ∈ Γ.gates (a.pair a) := by
  have hq : C.equalLabels ∈ Γ.gates (a.pair a) := (d.register C).equality
  have ht := d.turn _ (d.power_mem n)
  rw [shuffle_matrixAt] at ht
  exact Γ.mul _ (Γ.mul _ hq _ ht) _ hq

theorem Loop.endpoint (K₀ : Type) [Field K₀] [CharZero K₀] [Algebra K₀ ℂ]
    [FiniteDimensional ℚ K₀] {R : Submonoid (Op (X × X))}
    (ho : Over K₀ (R : Set (Op (X × X))))
    (hd : Displays R Γ (a.pair a)) (hf : ¬ IsProjection V) :
    BlockGraph R C.central ∨ Obstruction R C.central := by
  rcases d.classical C K₀ ho hd hf with hg | ⟨hp,i,hi⟩
  · exact Or.inl hg
  obtain ⟨n,hn,hg⟩ := ((synchronized_eventually C).and (C.gram_obstruction i hi)).exists
  exact Or.inr ⟨_,_,_,_,_,_,hn,hn.admitted hp ((hd _).mp (d.chosen_mem C n)),i,hg⟩

end Holant.Channel.Register