import Holant.ChannelFlagGrade

/-!
# A decreasing bound for the iteration

Compare the number of pairs still sharing a block and then the
number of nonzero cells. A block refinement decreases the first
number. In the absence of a refinement a scalar step decreases
the second. The bound is polynomial at bounded dimensions and arities.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


omit [Fintype D] [DecidableEq D] in
theorem refine_exists (w : C → D → ℝ) : ∃ q, Refines p q w := by
  let key := fun c i => (p c i,w c i)
  let rep : ∀ c, Set.range (key c) → D := fun _ a => a.property.choose
  have he : ∀ c a, key c (rep c a) = a.val := fun _ a => a.property.choose_spec
  refine ⟨fun c i => rep c ⟨key c i,i,rfl⟩,fun c i j => ?_⟩
  constructor
  · intro h
    have ht := congrArg (key c) h
    dsimp only at ht
    rw [he,he] at ht
    exact Prod.mk.inj ht
  · rintro ⟨h₁,h₂⟩
    exact congrArg (rep c) (Subtype.ext (Prod.ext h₁ h₂))

variable [Fintype C] [Fintype W]

def pairs := univ.filter (fun a : C × D × D => p a.1 a.2.1 = p a.1 a.2.2)

abbrev Cells (D : Type) (I : W → Type) := Σ v, I v → D

def support (f : Input K D I) := univ.filter (fun a : Cells D I => f a.1 a.2 ≠ 0)

def bound (f : Input K D I) :=
  (pairs p).card * (Fintype.card (Cells D I) + 1) + (support f).card

theorem bound_le (f : Input K D I) :
    bound p f ≤ Fintype.card C * Fintype.card D ^ 2 * (Fintype.card (Cells D I) + 1) +
      Fintype.card (Cells D I) := by
  have h : (pairs p).card ≤ Fintype.card C * Fintype.card D ^ 2 := by
    simpa [sq] using (pairs p).card_le_univ
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (support f).card_le_univ

theorem bound_refine {q : C → D → D} {w : C → D → ℝ}
    (hq : Refines p q w) (h : ¬ Scalar p w) (f g : Input K D I) :
    bound q g < bound p f := by
  have hl : pairs q ⊂ pairs p := by
    constructor
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,((hq _ _ _).mp (mem_filter.mp ht).2).1⟩
    · intro he
      apply h
      intro c i j e
      exact ((hq c i j).mp (mem_filter.mp (he
        (mem_filter.mpr ⟨mem_univ (c,i,j),e⟩))).2).2
  have ht := Nat.mul_le_mul_right (Fintype.card (Cells D I) + 1)
    (show (pairs q).card + 1 ≤ (pairs p).card from card_lt_card hl)
  rw [Nat.add_mul,one_mul] at ht
  have hm := (support g).card_le_univ
  unfold bound
  omega

theorem bound_delete (f : Input K D I) {w : C → D → ℝ} (h : ¬ Fixed pin f w) :
    bound p (grade pin f w) < bound p f := by
  refine Nat.add_lt_add_left (card_lt_card ?_) _
  constructor
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,((active pin).mp (mem_filter.mp ht).2).2⟩
  · intro he
    apply h
    intro v r hr
    exact ((active pin).mp (mem_filter.mp
      (he (mem_filter.mpr ⟨mem_univ (⟨v,r⟩ : Cells D I),hr⟩))).2).1


end Physical

end Holant.Channel.Filtration