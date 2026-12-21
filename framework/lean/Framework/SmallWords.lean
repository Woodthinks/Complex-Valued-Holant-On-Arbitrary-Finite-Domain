import Framework.DualCode


/-! Every position of a self-dual binary code of length at most six
lies in a word of weight two. The same argument applies on a small
set of coordinates that splits off. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix
variable {D : Type} [DecidableEq D] {i j : D}
def mask (s : Finset D) (x : D → K) (i : D) := if i ∈ s then x i else 0
def bits (s : Finset D) := mask s (1 : D → K)
def tick (x : K) := if x=1 then 1 else (0 : ℕ)

theorem bits_val (s : Finset D) (i : D) :
    bits s i = if i ∈ s then 1 else 0 := rfl

theorem flip_tick (a : K) : tick (a+1) + tick a = 1 := by
  revert a
  decide

variable [Fintype D] {C : Code D}

theorem Dual.tied (h : Dual C) (ne : i ≠ j) :
    bits {i,j} ∈ C ↔ ∀ x ∈ C, x i = x j := by
  rw [h]
  have eq (x : D → K) : x ⬝ᵥ bits {i,j} = x i + x j := by
    unfold dotProduct
    simp only [bits_val,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun k => k ∈ ({i,j} : Finset D)) = {i,j} by ext; simp]
    simp [ne]
  simp only [eq,plus_zero]

omit [DecidableEq D] in
theorem Dual.even (h : Dual C) {x : D → K} (m : x ∈ C) :
    Even (∑ j, tick (x j)) := by
  have e (a : K) : (tick a : K) = a*a := by
    revert a; decide
  rw [even_iff_two_dvd,← CharP.cast_eq_zero_iff K 2,Nat.cast_sum]
  simpa only [e] using (show ∑ j, x j*x j=0 from (h x).mp m x m)

omit [DecidableEq D] in
theorem Dual.separate (h : Dual C) (n : ¬ ∀ x ∈ C, x i=x j) :
    ∃ w ∈ C, w i=0 ∧ w j=1 := by
  push Not at n
  obtain ⟨w,k,f⟩ := n
  rcases bit (w i) with a|a <;> rcases bit (w j) with b|b
  · exact False.elim (f (a.trans b.symm))
  · exact ⟨w,k,a,b⟩
  · exact ⟨w+1,C.add_mem k h.ones,by rw [Pi.add_apply,a,Pi.one_apply,CharTwo.add_self_eq_zero],
      by rw [Pi.add_apply,b,zero_add,Pi.one_apply]⟩
  · exact False.elim (f (a.trans b.symm))

/-- Condition a random word to be one at i. Every position not tied
to i has conditional probability one half. -/
theorem Dual.short (h : Dual C) (s : Finset D) (hi : i ∈ s) (n : s.card ≤ 6)
    (closed : ∀ x ∈ C, mask s x ∈ C) :
    ∃ j ∈ s, i ≠ j ∧ bits {i,j} ∈ C := by
  classical
  by_contra! no
  let A := {x : D → K // x ∈ C ∧ x i=1}
  have _ : Nonempty A := ⟨1,h.ones,rfl⟩
  let m := Fintype.card A
  have mp : 0 < m := Fintype.card_pos
  have avg (j : D) (b : j ∈ s) :
      2 * (∑ x : A, tick (x.val j)) = m + (if j=i then m else 0) := by
    by_cases e : j=i
    · subst j
      have one (x : A) : tick (x.val i)=1 := by simp [tick,x.property.2]
      simp only [one,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,ite_true]
      exact two_mul _
    obtain ⟨w,t,g,z⟩ := h.separate (mt (h.tied (Ne.symm e)).mpr (no j b (Ne.symm e)))
    let f : A → A := fun x => ⟨x.val+w,C.add_mem x.property.1 t,by
      rw [Pi.add_apply,x.property.2,g,add_zero]⟩
    have inv : Function.Involutive f := by
      intro x
      apply Subtype.ext
      funext k
      change x.val k + w k + w k = x.val k
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have eq := Equiv.sum_comp (inv.toPerm f) (fun x => tick (x.val j))
    change ∑ x : A, tick (x.val j+w j) = _ at eq
    rw [z] at eq
    rw [ite_eq_right e,add_zero,two_mul]
    calc
      _ = (∑ x : A, tick (x.val j+1)) + ∑ x : A, tick (x.val j) := by rw [eq]
      _ = m := by rw [← Finset.sum_add_distrib]; simp [flip_tick,m]
  have large (x : A) : 4 ≤ ∑ j ∈ s, tick (x.val j) := by
    let b := s.filter (fun j => x.val j=1)
    have a : i ∈ b := Finset.mem_filter.mpr ⟨hi,x.property.2⟩
    have p : 0 < b.card := Finset.card_pos.mpr ⟨i,a⟩
    have v : mask s x.val = bits b := by
      funext j
      rcases bit (x.val j) with e|e <;> simp [bits,mask,b,e]
    have bm : bits b ∈ C := v ▸ closed _ x.property.1
    have ev := h.even bm
    have cp : ∑ j, tick (bits b j)=b.card := by
      simp [tick,bits_val]
    rw [cp,Nat.even_iff] at ev
    have ne : b.card ≠ 2 := by
      intro e
      obtain ⟨j,k,t,r⟩ := Finset.card_eq_two.mp e
      have sub : b ⊆ s := Finset.filter_subset _ _
      rw [r] at a bm sub
      simp only [Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with rfl | rfl
      · exact no k (sub (by simp)) t bm
      · exact no j (sub (by simp)) t.symm (by rwa [Finset.pair_comm])
    change 4 ≤ ∑ j ∈ s, if x.val j = 1 then 1 else 0
    rw [← Finset.card_filter]
    change 4 ≤ b.card
    omega
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun x _ => large x)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_comm] at lo
  have upper := Finset.sum_congr rfl avg
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    Finset.sum_ite_eq',ite_eq_left hi] at upper
  have k := Nat.mul_le_mul_right m n
  dsimp only [m] at *
  omega

end Holant.Framework.BinaryCode
