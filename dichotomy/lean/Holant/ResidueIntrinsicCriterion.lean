import Holant.ResidueIntrinsicFactor

/-! Recovering a letter from a decomposable transport.  Only the
positions in the transport need a spanning family. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}


variable (id₀ : ∀ i,J i) (U : ∀ i,J i → EndAt D k i)
  {x : (∀ i,D i) → k} {i : I}

def bundle (s : Finset I) (w : Choice id₀ s) := Weyl.kron (supply id₀ U w)

theorem transport_unique (hi : i ∈ s) (unit : ∀ i,U i (id₀ i) = 1)
    (span : ∀ u ∈ insert j s,∀ a : EndAt D k u,∃ r : J u → k,a = ∑ b,r b • U u b)
    (inj : Function.Injective (act x j))
    {d : J i → Choice id₀ (s.erase i) → ((∀ i,D i) → k) →ₗ[k] k}
    (h : Matching (fun a => act x j (U j a))
      (fun b w => together x i (U i b) (bundle id₀ U (s.erase i) w)) d)
    {A : EndAt D k j} (ht : Seed.Transported x j s A) :
    ∃ a,Related (k := k) A (U j a) := by
  obtain ⟨B,C,away,eq⟩ := separate_letter i ht
  obtain ⟨a,ea⟩ := span j (Finset.mem_insert_self _ _) A
  obtain ⟨b,eb⟩ := span i (Finset.mem_insert_of_mem hi) B
  obtain ⟨c,ec⟩ := word_span id₀ U unit
    (s := s.erase i) (fun u hu => span u (Finset.mem_insert_of_mem (Finset.mem_erase.mp hu).2))
    C away
  change Weyl.kron C = ∑ w,c w • bundle id₀ U (s.erase i) w at ec
  have left : ∑ z,a z • act x j (U j z) = act x j A := by rw [ea,map_sum]; simp
  have right := expansion (together x i) (v := U i) (w := bundle id₀ U (s.erase i)) eb ec
  have nonzero : act x j A ≠ 0 := fun e => ht.1 (inj (e.trans (map_zero _).symm))
  obtain ⟨z,r,nz,rel⟩ := h.detect (a := a) (b := b) (c := c)
    (left.trans (eq.trans right)) (left.symm ▸ nonzero)
  rw [left] at rel
  exact ⟨z,r,nz,inj (rel.trans (map_smul (act x j) r _).symm)⟩

theorem transport_related {A B : EndAt D k j} (ht : Seed.Transported x j s B)
    (hi : i ∈ s) (rel : Related (k := k) A B) : Seed.Transported x j s A := by
  obtain ⟨c,hc,rfl⟩ := rel
  obtain ⟨M,N,away,eq⟩ := separate_letter i ht
  apply transport_letter hi _ (smul_ne_zero hc ht.1) (c • M) N away
  rw [map_smul,eq,map_smul,LinearMap.smul_apply]

end Holant.Oracle.Chart.Intrinsic
