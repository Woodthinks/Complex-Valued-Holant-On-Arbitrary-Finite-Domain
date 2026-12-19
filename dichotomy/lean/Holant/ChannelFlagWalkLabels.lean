import Holant.ChannelFlagConcurrent
import Holant.ClassicalFiniteProjective

/-! From finite projective forms to uniform bounds on all paths between two indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset Gauge Pauli Pauli.FiniteForm
open scoped Classical

theorem finite_codes {α β : Type} [Fintype β] (P : α → Prop) (R : α → α → Prop)
    (code : {x // P x} → β)
    (ok : ∀ a b,code a = code b → R a.val b.val) :
    ∃ s : Finset α,s.card ≤ Fintype.card β ∧ ∀ a,P a → ∃ b ∈ s,R a b := by
  let T := Set.range code
  let _ : Fintype ↥T := Fintype.ofFinite _
  choose g hg using fun y : T => y.property
  let rep := fun y : T => (g y).val
  refine ⟨Finset.univ.image rep,card_image_le.trans ?_,fun a ha => ?_⟩
  · rw [card_univ]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  let b : T := ⟨code ⟨a,ha⟩,_,rfl⟩
  exact ⟨_,mem_image_of_mem rep (mem_univ b),ok ⟨a,ha⟩ (g b) (hg b).symm⟩

namespace Network
variable {J : Type} {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  (A : Network ℂ X) {d n : ℕ}

def Cap (i : J) (b : ℕ) : Prop :=
  ∃ s : Finset (Map ℂ (X i) (X i)),s.card ≤ b ∧
    ∀ M,A.path i i M → ∃ B ∈ s,∃ c : ℂ,M.val = c • B.val

theorem limited_of_cap (h : ∀ i,A.Cap i n) : A.Limited n := by
  intro i j
  by_cases ht : ∃ M,A.path i j M
  · obtain ⟨M,hm⟩ := ht
    obtain ⟨s,hs,hu⟩ := h i
    refine ⟨s.image M.comp,card_image_le.trans hs,fun B hb => ?_⟩
    obtain ⟨C,hc,a,ha⟩ := hu _ (A.comp hb (A.inv hm))
    refine ⟨_,mem_image_of_mem M.comp hc,a,?_⟩
    change B.val = a • (M.val * C.val)
    change M.back * B.val = a • C.val at ha
    rw [← Matrix.mul_smul,← ha,← Matrix.mul_assoc,M.val_back,Matrix.one_mul]
  exact ⟨∅,by simp,fun M hm => (ht ⟨M,hm⟩).elim⟩

def loops (i : J) : Set (Op (X i)) :=
  {U | Uᴴ * U = 1 ∧ ∃ B,A.path i i B ∧ ∃ c : ℂ,U = c • B.val}

def order (n : ℕ) : Prop :=
  ∀ i M,A.path i i M → ∃ c : ℂ,M.val ^ n = c • (1 : Op (X i))

theorem loop_system (h : A.order n) (i : J) : System (A.loops i) n where
  one := ⟨by rw [Matrix.conjTranspose_one,Matrix.mul_one],_,A.refl i,1,by rw [one_smul];rfl⟩
  unit _ hu := hu.1
  mul U hu V hv := by
    obtain ⟨hU,M,hm,x,hx⟩ := hu
    obtain ⟨hV,N',hn,y,hy⟩ := hv
    refine ⟨U * V,⟨?_,_,A.comp hn hm,x*y,?_⟩,1,(one_smul _ _).symm⟩
    · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU,Matrix.one_mul,hV]
    rw [hx,hy,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl
  exponent U hu := by
    obtain ⟨_,M,hm,x,hx⟩ := hu
    obtain ⟨c,hc⟩ := h i M hm
    exact ⟨x^n*c,by rw [hx,smul_pow,hc,smul_smul]⟩

end Network
end Holant.Channel.Filtration.Link
