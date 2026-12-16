import Holant.RankRule

/-!
# Transport of grids by matrix representations

A representation may have an idempotent as its identity. The fixed
right-hand input of a step absorbs this idempotent, even when a grid
exponent is zero.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix Channel.Register
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

structure Transform (f : Mat X → Mat Y) : Prop where
  mul : ∀ M N, f (M*N) = f M * f N
  alg : ∀ M, Alg M → Alg (f M)
  continuous : ∀ S : Set (Mat X), ∀ M, tab M ∈ cone (tab '' S) →
    tab (f M) ∈ cone (tab '' (f '' S))

variable {f : Mat X → Mat Y} {R : Submonoid (Mat X)} {T : Submonoid (Mat Y)}
variable {S : Set (Mat X)} {U : Set (Mat Y)} {A B : Mat X}

theorem Step.mono (h : Step S A B) {S' : Set (Mat X)} (e : S ⊆ S') : Step S' A B := by
  obtain ⟨l,hl,hc⟩ := h
  exact ⟨l,fun M hm => e (hl M hm),hc⟩

namespace Transform

variable (h : Transform f)
include h

theorem act_pow (A B : Mat X) (n : ℕ) :
    f (A ^ n * B) = f A ^ n * f B := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_assoc,Matrix.mul_assoc,h.mul,ih]

theorem act_words {l : List (Mat X)} {M : Mat X} (hm : M ∈ products l) (A : Mat X) :
    ∃ N ∈ products (l.map f), N * f A = f (M*A) := by
  induction l generalizing M with
  | nil =>
    obtain rfl := Set.mem_singleton_iff.mp hm
    exact ⟨1,Set.mem_singleton _,by rw [one_mul,one_mul]⟩
  | cons B l ih =>
    obtain ⟨k,U,hU,rfl⟩ := hm
    obtain ⟨V,hV,e⟩ := ih hU
    exact ⟨f B^k * V,⟨k,V,hV,rfl⟩,by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,e,h.act_pow]⟩

theorem step (hs : Step S A B) (e : ∀ M ∈ S, f M ∈ U) : Step U (f A) (f B) := by
  obtain ⟨l,hl,hc⟩ := hs
  refine ⟨l.map f,?_,?_⟩
  · intro M hM
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hM
    exact e N (hl N hN)
  let W := Set.range fun a : ↥(products l) => a.val * A
  have hW : tab B ∈ cone (tab '' W) := by
    apply cone_mono _ hc
    rintro _ ⟨a,rfl⟩
    exact subset_cone _ ⟨_,⟨a,rfl⟩,rfl⟩
  apply cone_mono _ (h.continuous W _ hW)
  rintro _ ⟨_,⟨_,⟨⟨M,hM⟩,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨N,hN,he⟩ := h.act_words hM A
  exact subset_cone _ ⟨⟨N,hN⟩,congrArg tab he⟩

theorem extend (ha : A ∈ R) (e : ∀ M ∈ R, f M ∈ T)
    (hs : Step (Carr R) A B) (hb : Alg B)
    {E : Set (Mat Y) → Prop} (s : Source E T) :
    Source E (enlarge T (f B)) ∧ ∀ M ∈ enlarge R B, f M ∈ enlarge T (f B) := by
  refine ⟨s.adjoin (e A ha) (h.step hs e) (h.alg B hb),?_⟩
  intro M hM
  change M ∈ Submonoid.closure (insert B (Carr R)) at hM
  induction hM using Submonoid.closure_induction with
  | mem C hC =>
    rcases hC with rfl|hc
    · exact mem_enlarge _ _
    · exact le_enlarge _ _ (e C hc)
  | one => exact le_enlarge _ _ (e 1 R.one_mem)
  | mul M N _ _ hm hn => rw [h.mul]; exact (enlarge _ _).mul_mem hm hn

end Transform
end Holant.Rank
