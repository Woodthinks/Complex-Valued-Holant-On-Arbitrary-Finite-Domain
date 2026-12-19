import Holant.ChannelFlagScanSpace

/-!
# Interpolation in a subalgebra of functions on a finite set
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]


omit [DecidableEq X] in
theorem interpolate (P : (X → K) → Prop) (h₀ : P 1)
    (hs : ∀ a b : K, ∀ {f g}, P f → P g → P (a • f + b • g))
    (hm : ∀ {f g}, P f → P g → P (f*g))
    (h : X → K) (d : ∀ x y, h x ≠ h y → ∃ f, P f ∧ f x ≠ f y) :
    P h := by
  classical
  suffices u : ∀ s : Finset X, ∃ f, P f ∧ ∀ x ∈ s, f x = h x by
    obtain ⟨f,hf,e⟩ := u univ
    exact (funext fun i => e i (mem_univ i)) ▸ hf
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,h₀,fun _ hu => False.elim (notMem_empty _ hu)⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    by_cases hx : f x = h x
    · exact ⟨f,hf,fun y e => (mem_insert.mp e).elim (fun a => a.symm ▸ hx) (he y)⟩
    have u (y : X) (hy : y ∈ s) : ∃ g, P g ∧ g x ≠ g y := by
      by_cases h' : h x = h y
      · exact ⟨f,hf,by rw [he y hy,← h']; exact hx⟩
      exact d _ _ h'
    have v : ∀ t : Finset X, t ⊆ s → ∃ g, P g ∧ g x ≠ 0 ∧ ∀ y ∈ t, g y = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact fun _ => ⟨1,h₀,one_ne_zero,fun _ hu => False.elim (notMem_empty _ hu)⟩
      | @insert y t _ ih =>
        intro sub
        obtain ⟨g,hg,hxg,ht⟩ := ih (Subset.trans (subset_insert _ _) sub)
        obtain ⟨q,hq,e⟩ := u y (sub (mem_insert_self _ _))
        refine ⟨_,hm hg (hs 1 (-q y) hq h₀),?_,?_⟩
        · rw [Pi.mul_apply]
          exact mul_ne_zero hxg (by simpa [sub_eq_add_neg] using sub_ne_zero.mpr e)
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · simp
        rw [Pi.mul_apply,ht z hz,zero_mul]
    obtain ⟨g,hg,hxg,ht⟩ := v s (Subset.rfl)
    refine ⟨_,hs 1 ((h x - f x) / g x) hf hg,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,div_mul_cancel₀ _ hxg]
      abel
    simp [ht y hy,he y hy]


end ReplayOp
end Holant.Channel.Filtration