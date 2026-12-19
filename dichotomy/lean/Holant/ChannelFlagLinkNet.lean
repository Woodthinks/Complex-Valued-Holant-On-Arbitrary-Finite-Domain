import Holant.ChannelFlagLinkMean

/-!
# Every connected family of links has a common splitting

Take all transported copies of the identity at a common base point.
The finite projective bound controls this set at every carrier. A link
induces a bijection on these sets, so their averages are compatible.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

structure Network (K : Type) [Field K] (X : J → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] where
  path : ∀ i j, Map K (X i) (X j) → Prop
  refl : ∀ i, path i i (Map.refl K (X i))
  inv : ∀ {i j} {A}, path i j A → path j i A.inv
  comp : ∀ {i j k} {A B}, path i j A → path j k B → path i k (B.comp A)

namespace Network

variable (N : Network K X) (w : ∀ i, X i → ℝ)

def Limited (b : ℕ) : Prop :=
  ∀ i j, ∃ s : Finset (Map K (X i) (X j)), s.card ≤ b ∧
    ∀ A, N.path i j A → ∃ B ∈ s, ∃ c : K, A.val = c • B.val

def Compatible : Prop := ∀ i j A, N.path i j A → Filtered (w i) (w j) A

def sources (i : J) := { r | ∃ A, N.path r i A }

theorem populated (i : J) : (N.sources i).Nonempty := ⟨i,_,N.refl i⟩

def root (i : J) : J := (N.populated i).choose

theorem reaches (i : J) : ∃ A, N.path (N.root i) i A := (N.populated i).choose_spec

variable {N w} {i j : J} {A : Map K (X i) (X j)}

theorem root_eq (h : N.path i j A) : N.root i = N.root j := by
  have he : N.sources i = N.sources j := by
    ext r
    exact ⟨fun ⟨B,hb⟩ => ⟨_,N.comp hb h⟩,fun ⟨B,hb⟩ => ⟨_,N.comp hb (N.inv h)⟩⟩
  have same {s t : Set J} (hs : s.Nonempty) (ht : t.Nonempty) (e : s = t) :
      hs.choose = ht.choose := by subst t; rfl
  exact same (N.populated i) (N.populated j) he

variable (N w) in
def candidates (i : J) : Set (Matrix (X i) (X i) K) :=
  {M | ∃ A, N.path (N.root i) i A ∧ transport (w (N.root i)) (w i) A 1 = M}

theorem lift_member (hf : N.Compatible w) (h : N.path i j A) {M : Matrix (X i) (X i) K}
    (hm : M ∈ N.candidates w i) :
    transport (w i) (w j) A M ∈ N.candidates w j := by
  obtain ⟨B,hb,rfl⟩ := hm
  change ∃ C, N.path (N.root j) j C ∧ transport (w (N.root j)) (w j) C 1 = _
  rw [← root_eq h]
  exact ⟨_,N.comp hb h,transport_comp (hf _ _ _ hb) (hf _ _ _ h) _⟩

theorem finite_candidates {b : ℕ} (hb : N.Limited b) (w : ∀ i, X i → ℝ) (i : J) :
    ∃ s : Finset (Matrix (X i) (X i) K), (s : Set _) = N.candidates w i ∧
      s.Nonempty ∧ s.card ≤ b := by
  obtain ⟨t,ht,he⟩ := hb (N.root i) i
  let s := t.image (fun B => transport (w (N.root i)) (w i) B 1)
  have sub (M) (hm : M ∈ N.candidates w i) : M ∈ s := by
    obtain ⟨A,ha,rfl⟩ := hm
    obtain ⟨B,hB,c,e⟩ := he _ ha
    exact mem_image.mpr ⟨B,hB,(projective e _).symm⟩
  have hcard : s.card ≤ b := card_image_le.trans ht
  refine ⟨s.filter (· ∈ N.candidates w i),?_,?_,(card_filter_le s _).trans hcard⟩
  · ext M
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨And.right,fun h => ⟨sub _ h,h⟩⟩
  obtain ⟨A,ha⟩ := N.reaches i
  have hm : transport (w (N.root i)) (w i) A 1 ∈ N.candidates w i := ⟨A,ha,rfl⟩
  exact ⟨_,mem_filter.mpr ⟨sub _ hm,hm⟩⟩

end Network

end Link
end Holant.Channel.Filtration