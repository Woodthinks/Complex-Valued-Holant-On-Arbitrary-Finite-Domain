import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-!
# First change of a marginal rank

A terminal cut has either a product marginal or a complete matrix
factor. The resulting ratios are d and 1/d. Minimal dependent sets
exhibit the first change and force equality of the two active dimensions.
All arithmetic below uses natural ranks without division.
-/

set_option autoImplicit false

namespace Holant.Pauli

namespace Change

variable {I : Type} [Fintype I] [DecidableEq I]

structure Ranks (I : Type) [Fintype I] [DecidableEq I] where
  dim : I → ℕ
  rank : Finset I → ℕ
  positive : ∀ s, 0 < rank s
  empty : rank ∅ = 1
  single : ∀ j, rank {j} = dim j
  pure : ∀ s, rank sᶜ = rank s
  either : ∀ j s, j ∉ s →
    rank (insert j s) = dim j * rank s ∨ rank s = dim j * rank (insert j s)

namespace Ranks

variable (R : Ranks I) {i j : I} {s : Finset I}

def independent (j : I) (s : Finset I) := R.rank (insert j s) = R.dim j * R.rank s
def dependent (j : I) (s : Finset I) := R.rank s = R.dim j * R.rank (insert j s)

theorem independent_empty (j : I) : R.independent j ∅ := by
  simp [independent,R.empty,R.single]

theorem full_dependent (j : I) : R.dependent j ({j} : Finset I)ᶜ := by
  have he : insert j ({j} : Finset I)ᶜ = (∅ : Finset I)ᶜ := by ext; simp
  simp only [dependent,he,R.pure,R.single,R.empty,mul_one]

theorem grows (hj : 1 < R.dim j) (h : R.independent j s) :
    R.rank s < R.rank (insert j s) := by
  rw [h]
  exact (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hj (R.positive s))

theorem drops (hj : 1 < R.dim j) (h : R.dependent j s) :
    R.rank (insert j s) < R.rank s := by
  rw [h]
  exact (one_mul _).symm.trans_lt
    (Nat.mul_lt_mul_of_pos_right hj (R.positive (insert j s)))

theorem find (j : I) (hj : 1 < R.dim j) :
    ∃ s, j ∉ s ∧ R.dependent j s ∧ s.Nonempty ∧
      ∀ t, t ⊂ s → R.independent j t := by
  let A := Finset.univ.filter fun s : Finset I => j ∉ s ∧
    R.rank s = R.dim j * R.rank (insert j s)
  have ha : A.Nonempty :=
    ⟨({j} : Finset I)ᶜ,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simp,R.full_dependent j⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image A Finset.card ha
  obtain ⟨hn,hd⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s,hn,hd,Finset.nonempty_iff_ne_empty.mpr ?_,?_⟩
  · intro e
    subst s
    exact (R.grows hj (R.independent_empty j)).not_ge (R.drops hj hd).le
  intro t ht
  have hjt : j ∉ t := fun h => hn (ht.1 h)
  exact (R.either j t hjt).resolve_right fun h =>
    (Finset.card_lt_card ht).not_ge (hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjt,h⟩))

theorem exchange (hj : 1 < R.dim j) (hi : i ∉ s) (hne : i ≠ j)
    (h : R.independent j s) (h' : R.dependent j (insert i s)) :
    R.dim i = R.dim j ∧ R.independent i s ∧ R.dependent i (insert j s) := by
  have h1 := R.grows hj h
  have h2 := R.drops hj h'
  have e : R.rank (insert i (insert j s)) = R.rank (insert j (insert i s)) := by
    rw [Finset.insert_comm]
  have left := R.either i s hi
  have right := R.either i (insert j s) (by simp [hne,hi])
  rw [e] at right
  have hL : R.independent i s := by
    apply left.resolve_right
    intro hl
    have hh : R.rank s ≥ R.rank (insert i s) := Nat.le_mul_of_pos_left _
      (show 0 < R.dim i by rw [← R.single]; exact R.positive _)
      |>.trans_eq hl.symm
    rcases right with hr|hr
    · have hh' : R.rank (insert j s) ≤ R.rank (insert j (insert i s)) :=
        (Nat.le_mul_of_pos_left _ (show 0 < R.dim i by rw [← R.single]; exact R.positive _)).trans_eq hr.symm
      omega
    have hx := Nat.mul_lt_mul_of_pos_left h2
      (show 0 < R.dim i by rw [← R.single]; exact R.positive _)
    rw [← hl,← hr] at hx
    omega
  have hR : R.dependent i (insert j s) := by
    unfold dependent
    rw [e]
    apply right.resolve_left
    intro hr
    have hx := Nat.mul_lt_mul_of_pos_left h1
      (show 0 < R.dim i by rw [← R.single]; exact R.positive _)
    rw [← hL,← hr] at hx
    omega
  refine ⟨?_,hL,hR⟩
  have he : R.dim i * R.dim i * R.rank s = R.dim j * R.dim j * R.rank s := by
    calc
      _ = R.dim i * R.rank (insert i s) := by rw [hL,mul_assoc]
      _ = R.dim j * R.rank (insert j s) := by rw [h',hR,e,mul_left_comm]
      _ = _ := by rw [h,mul_assoc]
  have hs := Nat.eq_of_mul_eq_mul_right (R.positive s) he
  rw [← pow_two,← pow_two] at hs
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hs

theorem pair (hj : 1 < R.dim j) (hne : i ≠ j) :
    R.independent j {i} ∨ (R.dim i = R.dim j ∧ R.rank {i,j} = 1) := by
  rcases R.either j {i} (by simp [hne.symm]) with h|h
  · exact Or.inl h
  obtain ⟨he,_,_⟩ := R.exchange hj (s := ∅) (by simp) hne (R.independent_empty j) h
  right
  refine ⟨he,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hj)
  rw [mul_one,Finset.pair_comm,← h,R.single,he]

/-- Every unpaired nontrivial position has a change point. One can
choose any member of an inclusion-minimal dependent set as the last
position before dependence. -/
theorem first (j : I) (hj : 1 < R.dim j) (unpaired : ∀ i, i ≠ j → R.rank {i,j} ≠ 1) :
    ∃ i s, i ≠ j ∧ i ∉ s ∧ j ∉ s ∧ R.dim i = R.dim j ∧
      R.independent j s ∧ R.independent i s ∧ R.independent j {i} ∧
      R.dependent j (insert i s) ∧ R.dependent i (insert j s) := by
  obtain ⟨S,hjS,hS,⟨i,hi⟩,hmin⟩ := R.find j hj
  let s := S.erase i
  have hi' : i ∉ s := Finset.notMem_erase _ _
  have ne : i ≠ j := fun h => hjS (h ▸ hi)
  have h1 : R.independent j s := hmin _ (Finset.erase_ssubset hi)
  have h2 : R.dependent j (insert i s) := by rwa [Finset.insert_erase hi]
  obtain ⟨he,hL,hR⟩ := R.exchange hj hi' ne h1 h2
  exact ⟨i,s,ne,hi',fun h => hjS (Finset.mem_of_mem_erase h),he,h1,hL,
    (R.pair hj ne).resolve_right (fun h => unpaired i ne h.2),h2,hR⟩

end Ranks

end Change

end Holant.Pauli

