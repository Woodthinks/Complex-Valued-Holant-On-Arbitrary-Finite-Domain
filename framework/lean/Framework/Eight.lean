import Framework.Critical
import Framework.Condition

/-! The eight-site theorem at the level of explicit contraction formulas.
Passing from these formulas to ordinary ordered diagrams is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Ports
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D] [Nonempty D]
variable {f : Table A D} {i j : A} {s : Finset A}

theorem Critical.large_pair (b : Critical f i s) (a : Bool) (big : 2 < s.card) :
    Large (marginal f s) (i,a) := by
  intro t hi c q
  let u := t.image Prod.fst
  have m : i ∈ u := Finset.mem_image.mpr ⟨(i,a),hi,rfl⟩
  have le : (u ∩ s).card < s.card :=
    (Finset.card_le_card Finset.inter_subset_left).trans_lt
      ((show u.card ≤ t.card from Finset.card_image_le).trans_lt (c.trans_lt big))
  have sub : both (u ∩ s) = both u ∩ both s := by ext; simp
  have cut : Sep (marginal f s) (both (u ∩ s)) := by
    rw [sub]
    exact (followed q).inter (marginal_on f s).sep
  have hj := Finset.mem_inter.mpr ⟨m,b.mem⟩
  exact b.fails (lift_cut b.large.ne Finset.inter_subset_right
    (both_mono (Finset.singleton_subset_iff.mpr hj)) cut (b.minimal _ hj le))

omit [Nonempty D] in
theorem contraction (f : Table A D) (s : Finset A) (j : A) :
    close (both {j})ᶜ (marginal f s) (fun z : A → D => pair z z) =
      fun x => (Fintype.card (A → D) : ℂ) * marginal f (s.erase j) x := by
  rw [← trace_cut f (Finset.erase_subset j s)]
  funext x
  refine Finset.sum_congr rfl fun z _ => (marginal_on f s) _ _ ?_
  intro p hp
  simp [paste,mem_both.mp hp]

theorem Critical.double (b : Critical f i s) (big : 2 < s.card)
    (hj : j ∈ s) (ne : i ≠ j) :
    ¬ Small (marginal (marginal f s) (both {i} ∪ both {j}))
      (both (both {i} ∪ both {j})) := by
  let I := both {i}
  let J := both {j}
  let w := marginal f s
  intro h
  have sep : Sep (marginal w (I ∪ J)) (both I) := by
    have link (a : Bool) : Sep (marginal w (I ∪ J)) (both {(i,a)}) :=
      marginal_cut (Finset.mem_union_left _ (mem_both.mpr (Finset.mem_singleton_self _)))
        (b.large_pair a big) h
    have e : both I = both {(i,false)} ∪ both {(i,true)} := by
      ext ⟨⟨k,q⟩,l⟩
      cases q <;> simp [I]
    rw [e]
    exact (link false).union (link true)
  have dis : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro p u v
    exact ne ((Finset.mem_singleton.mp (mem_both.mp u)).symm.trans
      (Finset.mem_singleton.mp (mem_both.mp v)))
  apply b.fails
  refine reflect_purity (fun z : A → D => pair z z) dis sep ?_ ?_
  · rw [show J = both {j} from rfl,contraction]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (marginal_ne (s.erase j) b.large.ne)
    exact fun hz => mul_ne_zero (card_ne A D) hx (congrFun hz x)
  · rw [show J = both {j} from rfl,contraction]
    exact (b.minimal _ (Finset.mem_erase.mpr ⟨ne,b.mem⟩)
      (Finset.card_erase_lt_of_mem hj)).scale

/-- One or two successive marginals witness failure on four, six, or
eight actual positions. The second marginal uses only retained sites. -/
theorem eight (h : ¬ Small f Finset.univ) :
    (∃ s : Finset A, 2 ≤ s.card ∧ s.card ≤ 4 ∧ ¬ Small (marginal f s) (both s)) ∨
    (∃ s : Finset A, ∃ t ⊆ both s, t.card = 4 ∧
      ¬ Small (marginal (marginal f s) t) (both t)) := by
  obtain ⟨i,hi⟩ := large_site h
  obtain ⟨s,b⟩ := critical hi
  by_cases k : s.card ≤ 4
  · exact .inl ⟨s,b.size,k,b.witness⟩
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne b.size i
  have dis : Disjoint (both {i}) (both {j}) := by
    apply Finset.disjoint_left.mpr
    intro p x y
    exact ne ((Finset.mem_singleton.mp (mem_both.mp y)).symm.trans
      (Finset.mem_singleton.mp (mem_both.mp x)))
  exact .inr ⟨s,_,Finset.union_subset (both_mono (Finset.singleton_subset_iff.mpr b.mem))
    (both_mono (Finset.singleton_subset_iff.mpr hj)),by
      rw [Finset.card_union_of_disjoint dis]; simp,b.double (by omega) hj ne.symm⟩

end Holant.Framework.Ports
