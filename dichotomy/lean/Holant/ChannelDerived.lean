import Holant.ChannelHarmonic

/-!
# The diagonal centralizer and its commutators

For the projected four-wire interaction N, let T consist of single-wire
operators whose diagonal actions commute with every coefficient of N.
This is a Lie subalgebra. Each coefficient of N remains in the span of
products [A,B] ⊗ [C,D] with A, B, C, D in T. The centralizer is defined
after projection, so no classification of compact Lie algebras is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem total_add (A B : Op X) : total (A+B) = total A + total B := by
  simp only [total,Matrix.add_kronecker,Matrix.kronecker_add]
  abel

omit [Fintype X] in
theorem total_smul (c : ℂ) (A : Op X) : total (c • A) = c • total A := by
  rw [total,Matrix.smul_kronecker,Matrix.kronecker_smul,← smul_add,total]

theorem total_bracket (A B : Op X) : total (ad A B) = ad (total A) (total B) := by
  have hz : ad A 1 = 0 := by rw [ad_def,Matrix.mul_one,Matrix.one_mul,sub_self]
  rw [show total B = B ⊗ₖ (1 : Op X) + (1 : Op X) ⊗ₖ B from rfl,map_add,ad_total,ad_total,hz,Matrix.kronecker_zero,Matrix.zero_kronecker,add_zero,zero_add]
  rfl

omit [DecidableEq X] in
theorem double_ad (A B C : Op X) : ad (ad A B) C = ad A (ad B C) - ad B (ad A C) := by
  simp only [ad_def,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

def centralizing (N : Op ((X × X) × Y)) : Submodule ℂ (Op X) where
  carrier := {A | ∀ i j, ad (total A) (block N i j) = 0}
  zero_mem' := by
    intro i j
    simp [ad_def,total]
  add_mem' := by
    intro A B ha hb i j
    rw [total_add,ad_add,ha i j,hb i j,add_zero]
  smul_mem' := by
    intro c A ha i j
    rw [total_smul,ad_swap,map_smul,ad_swap,ha i j,neg_zero,smul_zero,neg_zero]

theorem centralizing_bracket {N : Op ((X × X) × Y)} {A B : Op X}
    (ha : A ∈ centralizing N) (hb : B ∈ centralizing N) : ad A B ∈ centralizing N := by
  intro i j
  rw [total_bracket,double_ad,ha i j,hb i j,map_zero,map_zero,sub_self]

def commutatorPairs (T : Submodule ℂ (Op X)) : Submodule ℂ (Op (X × X)) :=
  Submodule.span ℂ {P | ∃ A ∈ T, ∃ B ∈ T, ∃ C ∈ T, ∃ D ∈ T, P = ad A B ⊗ₖ ad C D}

omit [DecidableEq X] in
theorem pair_member {T : Submodule ℂ (Op X)} {A B C D : Op X}
    (ha : A ∈ T) (hb : B ∈ T) (hc : C ∈ T) (hd : D ∈ T) :
    ad A B ⊗ₖ ad C D ∈ commutatorPairs T :=
  Submodule.subset_span ⟨A,ha,B,hb,C,hc,D,hd,rfl⟩

theorem commutatorPairs_stable {N : Op ((X × X) × Z)} {H : Op (X × Y)}
    (h : ∀ i j, block H i j ∈ centralizing N) :
    Stable H (commutatorPairs (centralizing N)) := by
  intro i j M hm
  let T := commutatorPairs (centralizing N)
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,B,hb,C,hc,D,hd,rfl⟩ := hx
    rw [ad_total]
    exact T.add_mem (pair_member (h i j) (centralizing_bracket ha hb) hc hd)
      (pair_member ha hb (h i j) (centralizing_bracket hc hd))
  | zero => rw [map_zero]; exact T.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact T.smul_mem c ha

variable [Fintype Y] [DecidableEq Y]

theorem nested_member {N : Op ((X × X) × Z)} {H : Op (X × Y)}
    (h : ∀ i j, block H i j ∈ centralizing N) :
    nested H ∈ blockIn (Y × Y) (commutatorPairs (centralizing N)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [nested_expansion]
  let T := commutatorPairs (centralizing N)
  exact T.sum_mem fun a _ => T.sum_mem fun b _ => pair_member (h _ _) (h _ _) (h _ _) (h _ _)

theorem Interaction.commutator_projection [Nonempty Y] {R : TypedReturns β} {H : Op (X × Y)}
    (h : Interaction R τX τY H) (hn : ¬Commuting H) :
    ∃ N : Op ((X × X) × (Y × Y)), Interaction R (τX.pair τX) (τY.pair τY) N ∧ N ≠ 0 ∧
      N ∈ blockIn (Y × Y) (commutatorPairs (centralizing N)) := by
  obtain ⟨i,j,hij⟩ := h.test_nonzero hn
  obtain ⟨N,hN,ht,hc,hp⟩ := harmonic_projection h h.nested_interaction
  have he : ∀ i j, block H i j ∈ centralizing N := hc
  refine ⟨N,hN,?_,hp _ (commutatorPairs_stable he) (nested_member he)⟩
  intro hz
  apply hij
  rw [← ht, hz,show block (0 : Op ((X × X) × (Y × Y))) i j = 0 from rfl,map_zero]

end Holant.Channel.Mixing