import Framework.Transverse
import Mathlib.Tactic.LinearCombination

/-! Reducing a failed pairing test to a smallest correlated marginal.
Only one distinguished site is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Ports
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D] [Nonempty D]
variable {f : Table A D} {i : A} {s : Finset A}

def Large (f : Table A D) (i : A) : Prop :=
  ∀ t : Finset A, i ∈ t → t.card ≤ 2 → ¬ Sep f t

omit [Fintype D] [Nonempty D] in
theorem large_site (h : ¬ Small f Finset.univ) : ∃ i, Large f i := by
  by_contra! e
  apply h
  intro i _
  specialize e i
  unfold Large at e
  push Not at e
  obtain ⟨t,hi,c,z⟩ := e
  exact ⟨t,Finset.subset_univ _,hi,c,z⟩

omit [Fintype A] [Fintype D] [Nonempty D] in
theorem Large.ne (h : Large f i) : f ≠ 0 := by
  rintro rfl
  exact h {i} (by simp) (by simp) (fun _ _ => by simp)

theorem marginal_cut (hi : i ∈ s) (large : Large f i)
    (h : Small (marginal f s) (both s)) : Sep (marginal f s) (both {i}) := by
  obtain ⟨a,sub,m,c,k⟩ := h (i,false) (mem_both.mpr hi)
  let t := a.image Prod.fst
  have st : t ⊆ s := Finset.image_subset_iff.mpr fun _ e => mem_both.mp (sub e)
  have it : i ∈ t := Finset.mem_image.mpr ⟨_,m,rfl⟩
  have ca : t.card ≤ a.card := Finset.card_image_le
  by_cases one : t.card ≤ 1
  · have eq : t = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨it,fun j hj => Finset.card_le_one.mp one j hj i it⟩
    rw [← eq]
    exact followed k
  have inj : Set.InjOn Prod.fst (a : Set (A × Bool)) :=
    Finset.card_image_iff.mp (show t.card = a.card by omega)
  have le : a ⊆ both t := fun p e => mem_both.mpr (Finset.mem_image_of_mem _ e)
  exfalso
  apply large t it (ca.trans c)
  apply transverse (reduce_cut st le k)
  intro j hj
  constructor
  · intro e g
    have bad : (j,true) = (j,false) := inj e g rfl
    simp at bad
  · intro e
    obtain ⟨⟨r,b⟩,m,hj'⟩ := Finset.mem_image.mp hj
    change r=j at hj'
    subst r
    cases b
    · exact (e m).elim
    · exact m

omit [Nonempty D] in
theorem full (f : Table A D) (x y : A → D) :
    marginal f Finset.univ (pair x y) =
      (Fintype.card (A → D) : ℂ) * (f x * conj (f y)) := by
  have e (x y : A → D) : paste Finset.univ x y = x := by funext i; simp [paste]
  simp only [marginal_pair,red,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem full_reflect (nz : f ≠ 0) (e : Sep (marginal f Finset.univ) (both s)) : Sep f s := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  change f x ≠ 0 at hx
  apply Sep.unscale (mul_ne_zero (card_ne A D) (show conj (f x) ≠ 0 from
    by simpa using hx))
  intro u v
  have q := e (pair u x) (pair v x)
  have same : paste s x x = x := by funext i; simp [paste]
  rw [paste_pair,paste_pair,same,full,full,full,full] at q
  dsimp only
  linear_combination q

structure Critical (f : Table A D) (i : A) (s : Finset A) : Prop where
  large : Large f i
  mem : i ∈ s
  fails : ¬ Sep (marginal f s) (both {i})
  minimal : ∀ t : Finset A, i ∈ t → t.card < s.card → Sep (marginal f t) (both {i})

theorem critical (b : Large f i) : ∃ s, Critical f i s := by
  classical
  let L := (Finset.univ : Finset (Finset A)).filter
    (fun t => i ∈ t ∧ ¬ Sep (marginal f t) (both {i}))
  have g : Finset.univ ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,
      fun e => b {i} (by simp) (by simp) (full_reflect b.ne e)⟩
  obtain ⟨s,h,m⟩ := Finset.exists_min_image L Finset.card ⟨_,g⟩
  obtain ⟨a,c⟩ := (Finset.mem_filter.mp h).2
  refine ⟨s,b,a,c,fun t it lt => ?_⟩
  by_contra k
  exact lt.not_ge (m t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,it,k⟩))

omit [Nonempty D] in
theorem Critical.size (b : Critical f i s) : 2 ≤ s.card := by
  by_contra! h
  have eq : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨b.mem,fun j hj => Finset.card_le_one.mp (by omega) j hj i b.mem⟩
  apply b.fails
  rw [← eq]
  exact (marginal_on f s).sep

theorem Critical.witness (b : Critical f i s) :
    ¬ Small (marginal f s) (both s) :=
  fun h => b.fails (marginal_cut b.mem b.large h)

end Holant.Framework.Ports
