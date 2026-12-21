import Framework.Ports

/-! A pairing failure is already witnessed by a single site lying
in no factor on one or two sites. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.Ports
open Structure BinaryFactors
variable {A D : Type} [DecidableEq A] {f : Table A D}

def Small (f : Table A D) (s : Finset A) : Prop :=
  ∀ i ∈ s, ∃ t ⊆ s, i ∈ t ∧ t.card ≤ 2 ∧ Sep f t

theorem small_zero (s : Finset A) : Small (0 : Table A D) s := by
  intro i hi
  exact ⟨{i},Finset.singleton_subset_iff.mpr hi,by simp,by simp,fun _ _ => by simp⟩

variable [Fintype A]

theorem atom (f : Table A D) (i : A) :
    ∃ a : Finset A, i ∈ a ∧ Sep f a ∧ ∀ s, i ∈ s → Sep f s → a ⊆ s := by
  classical
  let S := (Finset.univ : Finset (Finset A)).filter (fun s => i ∈ s ∧ Sep f s)
  have e : Sep f Finset.univ := On.sep (by intro x y h; rw [show x=y from funext fun j =>
    h j (Finset.mem_univ _)])
  have ex : S.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,e⟩⟩
  obtain ⟨a,ha,least⟩ := Finset.exists_min_image S Finset.card ex
  obtain ⟨hi,hf⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨a,hi,hf,fun s hs h => ?_⟩
  have m : a ∩ s ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_inter.mpr ⟨hi,hs⟩,hf.inter h⟩
  exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left (least _ m))

theorem Sep.collect {p : A → Finset A} (h : ∀ i, Sep f (p i)) (s : Finset A) :
    Sep f (s.biUnion p) := by
  induction s using Finset.induction_on with
  | empty =>
    have e (x y : A → D) : paste ∅ x y = y := by funext j; simp [paste]
    intro x y; simp [e,mul_comm]
  | @insert i s _ ih => rw [Finset.biUnion_insert]; exact (h i).union ih

theorem pairing {n : ℕ} {g : Tensor D n} (even : Even n) :
    Pairing g ↔ Small g Finset.univ := by
  constructor
  · intro h i _
    obtain ⟨_,p,size,eq⟩ := (pairing_iff_minors g).mp h
    exact ⟨block p (p i),Finset.subset_univ _,mem_block.mpr rfl,(size _).le,eq _⟩
  · intro h
    choose p inside cut least using atom g
    have compat (i j : Fin n) (hj : j ∈ p i) : p i = p j := by
      have hi : i ∈ p j := by
        by_contra z
        exact Finset.mem_compl.mp (least i _ (Finset.mem_compl.mpr z) (cut j).compl hj) (inside j)
      exact Finset.Subset.antisymm (least _ _ hi (cut j)) (least _ _ hj (cut i))
    have short : Short p := by
      classical
      intro t
      rw [Fintype.card_subtype]
      by_cases he : ∃ i, p i=t
      · obtain ⟨i,rfl⟩ := he
        obtain ⟨s,_,hi,c,l⟩ := h i (Finset.mem_univ _)
        refine (Finset.card_le_card ?_).trans ((Finset.card_le_card (least _ _ hi l)).trans c)
        intro j hj
        exact ((Finset.mem_filter.mp hj).2 : p j = p i) ▸ inside j
      · simp [show ∀ i, p i ≠ t from fun i q => he ⟨i,q⟩]
    obtain ⟨e,keep⟩ := short.complete even
    let q := fun i => (e i).1
    refine (pairing_iff_minors g).mpr ⟨even,q,block_size_of_equiv e,fun j => ?_⟩
    have eq : (block q j).biUnion p = block q j := by
      ext i
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨a,ha,hi⟩
        exact mem_block.mpr ((keep a i (compat a i hi)).symm.trans (mem_block.mp ha))
      · exact fun hi => ⟨i,hi,inside i⟩
    have u := Sep.collect cut (block q j)
    rw [eq] at u
    exact u

end Holant.Framework.Ports
