import Holant.ChannelInvariant
import Holant.ChannelGraph

/-!
# Sectors of a commuting interaction

The commuting coefficients form a star-closed generating family. Its
atomic projections give a joint spectral decomposition. Two distinct
atoms must have different coefficient tuples, since equality on the
generators would propagate to every element of their algebra.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

open Corners
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def generators (H : Op (X × Y)) : Set (Op X) := {A | ∃ i j, A = block H i j}

def generated (H : Op (X × Y)) : SA X := StarAlgebra.adjoin ℂ (generators H)

omit [Fintype Y] [DecidableEq Y] in
theorem generated_mem (H : Op (X × Y)) (i j : Y) : block H i j ∈ generated H :=
  StarAlgebra.subset_adjoin _ _ ⟨i,j,rfl⟩

variable {R : TypedReturns β} {H : Op (X × Y)}

theorem Interaction.generator_cases (h : Interaction R τX τY H) {M : Op X}
    (hm : M ∈ generators H ∪ star (generators H)) : ∃ i j, M = block H i j := by
  rcases hm with ha|ha
  · exact ha
  · change star M ∈ generators H at ha
    obtain ⟨i,j,he⟩ := ha
    exact ⟨j,i,by rw [← h.adjoint i j,← he,← Matrix.star_eq_conjTranspose,star_star]⟩

theorem Interaction.generator_commutes (h : Interaction R τX τY H) (hc : Commuting H)
    {M : Op X} (hm : M ∈ generated H) (i j : Y) : M * block H i j = block H i j * M := by
  change M ∈ Algebra.adjoin ℂ (generators H ∪ star (generators H)) at hm
  induction hm using Algebra.adjoin_induction with
  | mem A ha =>
    obtain ⟨k,l,rfl⟩ := h.generator_cases ha
    exact hc _ _ _ _
  | algebraMap c => exact Algebra.commutes c _
  | add _ _ _ _ ha hb => rw [Matrix.add_mul,ha,hb,Matrix.mul_add]
  | mul A B _ _ ha hb => rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,Matrix.mul_assoc]

theorem Interaction.atom_value (h : Interaction R τX τY H) (hc : Commuting H)
    {P : Op X} (hp : Atom (generated H) P) (i j : Y) :
    ∃ c : ℂ, block H i j * P = c • P := by
  obtain ⟨c,he⟩ := hp.scalar (generated_mem H i j)
  rw [h.generator_commutes hc hp.mem,Matrix.mul_assoc,hp.idem] at he
  exact ⟨c,he⟩

theorem Interaction.same_values (h : Interaction R τX τY H) (P Q : Op X)
    (he : ∀ i j, ∃ c : ℂ, block H i j * P = c • P ∧ block H i j * Q = c • Q)
    {M : Op X} (hm : M ∈ generated H) :
    ∃ c : ℂ, M * P = c • P ∧ M * Q = c • Q := by
  change M ∈ Algebra.adjoin ℂ (generators H ∪ star (generators H)) at hm
  induction hm using Algebra.adjoin_induction with
  | mem A ha =>
    obtain ⟨i,j,rfl⟩ := h.generator_cases ha
    exact he _ _
  | algebraMap c =>
    refine ⟨c,?_,?_⟩ <;> rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha,ha'⟩ := ha
    obtain ⟨b,hb,hb'⟩ := hb
    exact ⟨a+b,by rw [Matrix.add_mul,ha,hb,add_smul],by rw [Matrix.add_mul,ha',hb',add_smul]⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a,ha,ha'⟩ := ha
    obtain ⟨b,hb,hb'⟩ := hb
    exact ⟨b*a,by rw [Matrix.mul_assoc,hb,Matrix.mul_smul,ha,smul_smul],
      by rw [Matrix.mul_assoc,hb',Matrix.mul_smul,ha',smul_smul]⟩

variable {I : Type} [Fintype I]

structure Sectors (H : Op (X × Y)) (P : I → Op X) (z : I → Y → Y → ℂ) : Prop where
  atom : ∀ i, Atom (generated H) (P i)
  orth : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1
  value : ∀ i a b, block H a b * P i = z i a b • P i
  distinct : ∀ i j, i ≠ j → ∃ a b, z i a b ≠ z j a b

theorem Interaction.sectors (h : Interaction R τX τY H) (hc : Commuting H) :
    ∃ (s : Finset (Op X)) (z : ↥s → Y → Y → ℂ), Sectors H (fun i : ↥s => i.val) z := by
  classical
  obtain ⟨s,hs⟩ := full_atomic (generated H).one_mem Matrix.isHermitian_one
  have hv (i : ↥s) (a b : Y) := h.atom_value hc (hs.atom i i.property) a b
  choose z hz using hv
  refine ⟨s,z,fun i => hs.atom i i.property,fun i j hij =>
    hs.orth _ i.property _ j.property (fun e => hij (Subtype.ext e)),?_,hz,?_⟩
  · exact (Finset.sum_attach s (fun x => x)).trans hs.total
  · intro i j hij
    by_contra! he
    have hv' (a b : Y) : ∃ c : ℂ, block H a b * i.val = c • i.val ∧
        block H a b * j.val = c • j.val :=
      ⟨z i a b,hz i a b,by rw [he a b]; exact hz j a b⟩
    obtain ⟨c,hi,hj⟩ := h.same_values _ _ hv' (hs.atom i i.property).mem
    rw [hs.orth _ i.property _ j.property (fun e => hij (Subtype.ext e))] at hj
    have hcz := (smul_eq_zero.mp hj.symm).resolve_right (hs.atom j j.property).ne_zero
    rw [hcz,zero_smul,(hs.atom i i.property).idem] at hi
    exact (hs.atom i i.property).ne_zero hi

variable {P : I → Op X} {z : I → Y → Y → ℂ}

omit [Fintype Y] [DecidableEq Y] in
theorem Sectors.expansion (s : Sectors H P z) (a b : Y) :
    block H a b = ∑ i, z i a b • P i := by
  simp only [← s.value,← Matrix.mul_sum,s.total,Matrix.mul_one]

theorem Sectors.adjoint (s : Sectors H P z) (h : Interaction R τX τY H) (hc : Commuting H)
    (i : I) (a b : Y) : star (z i a b) = z i b a := by
  have he := congrArg Matrix.conjTranspose (s.value i a b)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,(s.atom i).herm,h.adjoint,
    h.generator_commutes hc (s.atom i).mem,s.value] at he
  exact (smul_left_injective ℂ (s.atom i).ne_zero) he.symm

theorem Sectors.nontrivial [Nonempty X] (s : Sectors H P z) (h : Interaction R τX τY H)
    (hn : H ≠ 0) : ∃ i j : I, i ≠ j := by
  by_contra! he
  apply hn
  apply block_ext
  intro a b
  have hs : block H a b = 0 := by
    rw [s.expansion]
    by_cases hv : Nonempty I
    · obtain ⟨i⟩ := hv
      have hp (j : I) : z j a b = z i a b := by rw [he j i]
      have ht := h.traceless a b
      rw [s.expansion] at ht
      simp only [hp,← Finset.smul_sum,s.total,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
        mul_eq_zero, (card_ne X),or_false] at ht ⊢
      rw [ht,zero_smul]
    · let _ : IsEmpty I := not_nonempty_iff.mp hv
      simp
  exact hs

end Holant.Channel.Mixing