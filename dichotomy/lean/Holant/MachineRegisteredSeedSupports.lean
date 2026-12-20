import Holant.MachineRegisteredSeedMovement

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

include h

variable (faithful : Faithful x free) {i : I} (hi : free i)

include faithful hi in
theorem minimal_image {s : Finset I} (m : Minimal x i free s) :
    Minimal y (number i) valid (s.map number) := by
  obtain ⟨allowed,adm,least⟩ := m
  refine ⟨?_,h.admissible_up i s adm,?_⟩
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    exact ⟨fun eq => (allowed j hj).1 (number.injective eq),(h.matchFree j).mp (allowed j hj).2⟩
  · intro t sub hit
    let r := s.filter fun j => number j ∈ t
    have proper : r ⊂ s := by
      refine ⟨Finset.filter_subset _ _,fun subset => sub.2 ?_⟩
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
      exact (Finset.mem_filter.mp (subset hj)).2
    apply least r proper
    refine h.admissible_down faithful hi ?_ hit
    intro j present
    obtain ⟨k,hk,e⟩ := Finset.mem_map.mp (sub.1 present)
    exact Finset.mem_filter.mpr ⟨number.injective e ▸ hk,present⟩

include faithful hi in
theorem minimal_preimage {t : Finset L} (m : Minimal y (number i) valid t) :
    ∃ s : Finset I,t = s.map number ∧ Minimal x i free s := by
  obtain ⟨allowed,adm,least⟩ := m
  let s := Finset.univ.filter fun j => number j ∈ t
  have mem (j : I) : j ∈ s ↔ number j ∈ t := by simp [s]
  have hit : Admits x i s := h.admissible_down faithful hi (fun j => (mem j).mpr) adm
  have subset : s.map number ⊆ t := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    exact (mem j).mp hj
  have same : t = s.map number := Finset.Subset.antisymm
    (Classical.byContradiction fun ne => least _ ⟨subset,ne⟩ (h.admissible_up _ _ hit)) subset
  refine ⟨s,same,?_,hit,?_⟩
  · intro j hj
    have visible := allowed (number j) ((mem j).mp hj)
    exact ⟨fun e => visible.1 (congrArg number e),(h.matchFree j).mpr visible.2⟩
  · intro r sub seen
    refine least (r.map number) ?_ (h.admissible_up _ _ seen)
    refine ⟨?_,?_⟩
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
      exact (mem j).mp (sub.1 hj)
    · intro sup
      apply sub.2
      intro j present
      obtain ⟨l,hl,e⟩ := Finset.mem_map.mp (sup ((mem j).mp present))
      exact number.injective e ▸ hl

include faithful hi in
theorem detected_iff (A : Matrix (D i) (D i) Ω) :
    Detected x i free A ↔ Detected y (number i) valid (h.letterMap i A) := by
  have size := Fintype.card_congr (letter i)
  constructor
  · rintro ⟨nz,one|⟨s,small,move⟩⟩
    · exact ⟨(h.letter_ne _ _).mpr nz,.inl (size.symm.trans one)⟩
    · exact ⟨(h.letter_ne _ _).mpr nz,.inr
        ⟨_,h.minimal_image faithful hi small,(h.transported_iff i s A).mp move⟩⟩
  · rintro ⟨nz,one|⟨t,small,move⟩⟩
    · exact ⟨(h.letter_ne _ _).mp nz,.inl (size.trans one)⟩
    · obtain ⟨s,rfl,m⟩ := h.minimal_preimage faithful hi small
      exact ⟨(h.letter_ne _ _).mp nz,.inr ⟨s,m,(h.transported_iff i s A).mpr move⟩⟩

include faithful hi in
theorem word_data (given : LineWords x i free) : LineWords y (number i) valid := by
  intro dim t small T seen
  obtain ⟨s,rfl,m⟩ := h.minimal_preimage faithful hi small
  have size : 1 < Fintype.card (D i) := (Fintype.card_congr (letter i)).symm ▸ dim
  have pulled := (h.detected_iff faithful hi (h.letterPull i T)).mpr (by
    rw [h.letter_right]
    exact seen)
  obtain ⟨B,off,found,eq⟩ := given size s m _ pulled
  refine ⟨h.expand B,h.expand_off off,?_,?_⟩
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    rw [h.expand_number]
    exact (h.detected_iff faithful (m.1 j hj).2 (B j)).mp (found j hj)
  · have out := (h.exact_eq_iff i (h.letterPull i T) B).mpr eq
    rw [h.letter_right] at out
    exact out

end Gauge
end Holant.Oracle.Chart.Seed
