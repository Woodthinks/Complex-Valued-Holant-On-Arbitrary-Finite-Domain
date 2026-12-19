import Holant.MachineInverseMass

/-!
# Elimination of an arbitrary finite additive coordinate

A live output row has a live lift. The previous correlation calculation
gives a common translated ratio on all these lifts. Affine triples of
lifts therefore witness the translation rule on the output.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar

variable {G T K : Type} [AddCommGroup G] [AddCommGroup T] [Fintype T] [Field K]
variable {p : ℕ} [CharP K p]
variable (u : T →+ G) {f : G → K} {x d : G}

omit [CharP K p] in
theorem representative (hx : aggregate u f x ≠ 0) : ∃ t, f (x+u t) ≠ 0 := by
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨t,ht⟩

omit [CharP K p] in
theorem translated_shift (t : T) :
    aggregate u f (x+u t+d) = aggregate u f (x+d) := by
  rw [show x+u t+d=x+d+u t by abel,translated]

theorem Regular.move_sum (h : Regular f) (hp : Fintype.card T < p)
    {y : G} (hx : aggregate u f x ≠ 0) (ht : aggregate u f (x+d) ≠ 0)
    (hy : aggregate u f y ≠ 0) : aggregate u f (y+d) ≠ 0 := by
  obtain ⟨a,ha⟩ := representative u hx
  obtain ⟨b,hb⟩ := representative u hy
  obtain ⟨z,hz,he⟩ := h.lift u hp ha (by rwa [translated]) (d := d)
    (by rwa [translated_shift])
  rw [← translated_shift u b,he _ hb,translated]
  exact mul_ne_zero (div_ne_zero (h.move ha hz hb) hb) hy

theorem Regular.aggregate (h : Regular f) (hp : Fintype.card T < p) :
    Regular (Polar.aggregate u f) where
  move := fun hx hd hy => h.move_sum u hp hx hd hy
  law := by
    intro d x y z hx hy hz
    by_cases ht : Polar.aggregate u f (x+d) = 0
    · have h' : Polar.aggregate u f (y+d) = 0 := by
        by_contra ne
        exact h.move_sum u hp hy ne hx ht
      simp [ratio,ht,h']
    obtain ⟨a,ha⟩ := representative u hx
    obtain ⟨b,hb⟩ := representative u hy
    obtain ⟨c,hc⟩ := representative u hz
    obtain ⟨e,_,he⟩ := h.lift u hp ha (by rwa [translated]) (d := d)
      (by rwa [translated_shift])
    have rule (x : G) (a : T) (h1 : Polar.aggregate u f x ≠ 0) (h2 : f (x+u a) ≠ 0) :
        ratio (Polar.aggregate u f) d x = ratio f e (x+u a) := by
      rw [ratio,← translated_shift u a,he _ h2,translated,mul_div_cancel_right₀ _ h1]
    have hs : Polar.aggregate u f (x-y+z) ≠ 0 := by
      rw [add_comm]
      exact h.move_sum u hp hy (by rwa [add_sub_cancel]) hz
    have eq : x-y+z+u (a-b+c) = x+u a-(y+u b)+(z+u c) := by
      rw [map_add,map_sub]
      abel
    have hq : f (x-y+z+u (a-b+c)) ≠ 0 := by rw [eq]; exact h.stable ha hb hc
    rw [rule x a hx ha,rule y b hy hb,rule z c hz hc,rule _ _ hs hq,eq]
    exact h.law e _ _ _ ha hb hc

end Holant.Oracle.Polar
