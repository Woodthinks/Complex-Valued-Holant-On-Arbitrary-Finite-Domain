import Holant.CookPoolUnit
import Holant.RankReindex

/-!
# Rank steps as polynomial-time oracle reductions

The reindexing is fixed by the bundle. The number field may grow with
the fixed list of gates and remains independent of the network size.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Holant.Interpolation Holant.Rank Oracle
variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {A : Bundle C} {ε : Bool} {ok : Answer → Prop} {S : Set (Gate A D)}

theorem FiniteSupply.insert_step (s : FiniteSupply ε ok S) (one : 1 ∈ S)
    (hs : Common S) {V U : Gate A D} (hv : V ∈ S) (h : Step S V U) (hu : Alg U) :
    FiniteSupply ε ok (insert U S) := by
  obtain ⟨l,hl,hh⟩ := h.span
  exact s.insert_grid one l (fun M hm => ⟨hl M hm,hs.alg _ (hl M hm)⟩)
    ⟨hv,hs.alg _ hv⟩ hu hh

variable [Fintype X] [DecidableEq X]

def Offers (ε : Bool) (ok : Answer → Prop) (e : X ≃ State A D) (T : Set (Mat X)) :=
  FiniteSupply ε ok (Rank.change e '' T)

theorem offers_rule (ε : Bool) (ok : Answer → Prop) (e : X ≃ State A D) :
    Rule (Offers ε ok e) := by
  constructor
  · intro S T s sub
    exact FiniteSupply.restrict s (Set.image_mono sub)
  intro R V U s hs hv h hu
  have one : (1 : Gate A D) ∈ Rank.change e '' Carr R := ⟨1,R.one_mem,map_one _⟩
  have ht := FiniteSupply.insert_step s one (hs.reindex e) ⟨V,hv,rfl⟩ (h.reindex e)
    (fun _ _ => hu _ _)
  exact (ht.monoid (Or.inr one)).restrict (enlarged_reindex e R U)

theorem FiniteSupply.to_source (s : FiniteSupply ε ok S) (one : 1 ∈ S) (h : Common S) :
    Source (FiniteSupply ε ok) (Submonoid.closure S) := by
  refine ⟨⟨fun a sub => a.restrict sub,?_⟩,s.monoid one,h.monoid⟩
  intro R V U t hs hv step hu
  exact (t.insert_step R.one_mem hs hv step hu).monoid (Or.inr R.one_mem)

theorem source_of_offers {e : X ≃ State A D} {T : Set (Mat X)}
    (s : Offers ε ok e T) (one : 1 ∈ T) (h : Common T) :
    Source (Offers ε ok e) (Submonoid.closure T) := by
  refine ⟨offers_rule _ _ _,?_,h.monoid⟩
  apply (FiniteSupply.monoid s ⟨1,one,map_one _⟩).restrict
  rintro _ ⟨M,hM,rfl⟩
  let H := Submonoid.closure (Rank.change e '' T)
  change M ∈ Submonoid.closure T at hM
  change Rank.change e M ∈ H
  induction hM using Submonoid.closure_induction with
  | mem a ha => exact Submonoid.subset_closure ⟨a,ha,rfl⟩
  | one => rw [map_one]; exact H.one_mem
  | mul a b _ _ ha hb => rw [map_mul]; exact H.mul_mem ha hb

end Holant.Cook.Directed
