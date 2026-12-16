import Holant.RankRule
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Equivariant grid certificates. A physical bundle may use a
permutation of its state coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix Channel.Register
variable {D X : Type} [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X]

theorem map_products {l : List (Mat X)} {V : Mat X} (f : Mat X ≃ₐ[ℂ] Mat D)
    (hv : V ∈ products l) : f V ∈ products (l.map f) := by
  induction l generalizing V with
  | nil =>
    obtain rfl := Set.mem_singleton_iff.mp hv
    simp only [List.map_nil,products,map_one,Set.mem_singleton_iff]
  | cons M l ih =>
    obtain ⟨n,B,hB,rfl⟩ := hv
    exact ⟨n,f B,ih hB,by rw [map_mul,map_pow]⟩

abbrev change (e : X ≃ D) : Mat X ≃ₐ[ℂ] Mat D := Matrix.reindexAlgEquiv ℂ ℂ e

variable {S : Set (Mat X)} {A B : Mat X}

theorem reindex_cone (e : X ≃ D) (h : tab A ∈ cone (tab '' S)) :
    tab (change e A) ∈ cone (tab '' (change e '' S)) := by
  let f := fun v : X × X → ℂ => fun p : D × D => v (e.symm p.1,e.symm p.2)
  apply cone_substitution (f := f) (fun p => Regular.var _) (fun _ _ a => ⟨a,rfl⟩) _ h
  rintro _ ⟨M,hm,rfl⟩
  exact subset_cone _ ⟨_,⟨M,hm,rfl⟩,rfl⟩

theorem Step.reindex (h : Step S A B) (e : X ≃ D) :
    Step (change e '' S) (change e A) (change e B) := by
  obtain ⟨l,hl,hc⟩ := h
  refine ⟨l.map (change e),?_,?_⟩
  · intro M hm
    obtain ⟨N,hn,rfl⟩ := List.mem_map.mp hm
    exact ⟨N,hl _ hn,rfl⟩
  let T := Set.range fun a : ↥(products l) => a.val * A
  have hh : tab B ∈ cone (tab '' T) := by
    apply cone_mono _ hc
    rintro _ ⟨a,rfl⟩
    exact subset_cone _ ⟨_,⟨a,rfl⟩,rfl⟩
  apply cone_mono _ (reindex_cone e hh)
  rintro _ ⟨_,⟨_,⟨⟨M,hM⟩,rfl⟩,rfl⟩,rfl⟩
  exact subset_cone _ ⟨⟨_,map_products (change e) hM⟩,
    congrArg tab (map_mul (change e) M A).symm⟩

theorem Common.reindex (h : Common S) (e : X ≃ D) : Common (change e '' S) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  rintro _ ⟨M,hM,rfl⟩ i j
  exact h M hM (e.symm i) (e.symm j)

theorem enlarged_reindex (e : X ≃ D) (R : Submonoid (Mat X)) (U : Mat X) :
    change e '' Carr (enlarge R U) ⊆
      Carr (Submonoid.closure (insert (change e U) (change e '' Carr R))) := by
  rintro _ ⟨M,hM,rfl⟩
  change M ∈ Submonoid.closure (insert U (Carr R)) at hM
  let H := Submonoid.closure (insert (change e U) (change e '' Carr R))
  change change e M ∈ H
  induction hM using Submonoid.closure_induction with
  | mem a ha =>
    refine Submonoid.subset_closure ?_
    rcases ha with rfl|h
    · exact Or.inl rfl
    · exact Or.inr ⟨a,h,rfl⟩
  | one => rw [map_one]; exact H.one_mem
  | mul a b _ _ ha hb => rw [map_mul]; exact H.mul_mem ha hb

end Holant.Rank
