import Holant.ChannelClassical
import Holant.CookIndependent

/-!
# Isolating a pair in a nonnegative symmetric matrix

Among distinct colors maximize W(a,b)^2 / (W(a,a)W(b,b)). When all
principal contrasts are strict and at least one off-diagonal is positive,
this maximum lies strictly between zero and one. The product of the two
ratios to these anchors is maximal precisely on their two colors.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.PairModel

variable {I : Type} (W : Matrix I I ℝ)

def ratio (a b : I) := W a b ^ 2 / (W a a * W b b)

structure Best (a b : I) : Prop where
  valid : Channel.StrictClassical W
  dist : a ≠ b
  pos : 0 < ratio W a b
  bound : ∀ i j, i ≠ j → ratio W i j ≤ ratio W a b

def Match (a b i j : I) : Prop := W i i = W a a ∧ W j j = W b b ∧ W i j = W a b

variable {W} {a b i j : I}

theorem best_exists [Fintype I] (h : Channel.StrictClassical W) : ∃ a b, Best W a b := by
  classical
  obtain ⟨i,j,ne,pos⟩ := h.2.2.2.2
  let s : Finset (I × I) := Finset.univ.filter fun p => p.1 ≠ p.2
  have m (x y : I) (he : x ≠ y) : (x,y) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨⟨a,b⟩,hab,mx⟩ :=
    Finset.exists_max_image s (fun p => ratio W p.1 p.2) ⟨_,m i j ne⟩
  have hp : 0 < ratio W i j :=
    div_pos (pow_pos pos _) (mul_pos (h.2.2.1 i) (h.2.2.1 j))
  exact ⟨a,b,h,(Finset.mem_filter.mp hab).2,hp.trans_le (mx _ (m i j ne)),
    fun x y ne => mx _ (m x y ne)⟩

theorem attainment {J : Type} [Fintype J] {f g : J → ℝ}
    (hn : ∀ i, 0 ≤ f i) (hp : ∀ i, 0 < g i) (hle : ∀ i, f i ≤ g i)
    (eq : ∏ i, f i = ∏ i, g i) (j : J) : f j = g j := by
  have p : ∀ i, 0 < f i := by
    have all : (∏ i, f i) ≠ 0 := by
      rw [eq]
      exact (Finset.prod_pos (fun i _ => hp i)).ne'
    exact fun i => lt_of_le_of_ne (hn i) (Ne.symm (Finset.prod_ne_zero_iff.mp all i
      (Finset.mem_univ _)))
  by_contra h
  have lt := Finset.prod_lt_prod₀ (s := Finset.univ) (fun i _ => p i)
    (fun i _ => hle i) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hle j) h⟩
  exact lt.ne eq

namespace Best
variable (h : Best W a b)
include h

theorem symmetric (i j) : W i j = W j i := h.valid.2.1 i j
theorem diag (i) : 0 < W i i := h.valid.2.2.1 i

theorem nonnegative (i j) : 0 ≤ ratio W i j :=
  div_nonneg (sq_nonneg _) (mul_pos (h.diag _) (h.diag _)).le

theorem diagonal (i) : ratio W i i = 1 := by
  rw [ratio,sq,div_self (mul_pos (h.diag i) (h.diag i)).ne']

theorem flip (i j) : ratio W i j = ratio W j i := by
  rw [ratio,ratio,h.symmetric i j,mul_comm (W i i)]

theorem lt : ratio W a b < 1 :=
  (div_lt_one (mul_pos (h.diag _) (h.diag _))).mpr (h.valid.2.2.2.1 a b h.dist)

theorem edge : 0 < W a b := by
  refine lt_of_le_of_ne (h.valid.1 a b) ?_
  intro e
  have hp := h.pos
  simp [ratio,← e] at hp

theorem transfer (e : Match W a b i j) : Best W i j := by
  have r : ratio W i j = ratio W a b := by rw [ratio,ratio,e.1,e.2.1,e.2.2]
  refine ⟨h.valid,?_,by rw [r]; exact h.pos,fun x y n => by rw [r]; exact h.bound x y n⟩
  intro eq
  have hl := h.lt
  rw [← r,eq,h.diagonal] at hl
  exact lt_irrefl _ hl

theorem away (k : I) (ha : k ≠ a) (hb : k ≠ b) :
    ratio W k a * ratio W k b < ratio W a b := by
  have le := mul_le_mul (h.bound k a ha) (h.bound k b hb) (h.nonnegative k b) h.pos.le
  exact le.trans_lt (by simpa using mul_lt_mul_of_pos_left h.lt h.pos)

theorem maximum (k : I) : ratio W k a * ratio W k b ≤ ratio W a b := by
  by_cases e : k = a
  · rw [e,h.diagonal,one_mul]
  by_cases f : k = b
  · rw [f,h.diagonal,mul_one,h.flip b a]
  exact (h.away k e f).le

theorem equality (k : I) (e : ratio W k a * ratio W k b = ratio W a b) :
    k = a ∨ k = b := by
  by_cases ha : k = a
  · exact Or.inl ha
  exact Or.inr (Classical.byContradiction fun hb => (h.away k ha hb).ne e)

end Best

end Holant.Cook.PairModel
