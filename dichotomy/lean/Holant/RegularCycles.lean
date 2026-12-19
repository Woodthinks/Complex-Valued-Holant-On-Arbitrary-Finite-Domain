import Holant.RegularMatch
import Mathlib.GroupTheory.Perm.Fin

/-! Cycling occurrences of a shared function, independently on every fiber. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular

open Physical
open scoped Classical

private theorem rotate {A : Type} [Finite A] (h : ∀ a : A, ∃ b, b ≠ a) :
    ∃ s : Equiv.Perm A, ∀ a, s a ≠ a := by
  cases isEmpty_or_nonempty A with
  | inl _ => exact ⟨1,fun a => isEmptyElim a⟩
  | inr hA =>
    let _ := Fintype.ofFinite A
    obtain ⟨a⟩ := hA
    obtain ⟨b,hab⟩ := h a
    have ht : 2 ≤ Fintype.card A := Fintype.one_lt_card_iff_nontrivial.mpr ⟨b,a,hab⟩
    let e := Fintype.equivFin A
    refine ⟨e.trans ((finRotate _).trans e.symm),fun x hx => ?_⟩
    have hn : finRotate _ (e x) ≠ e x := by
      rw [← Equiv.Perm.mem_support,support_finRotate_of_le ht]
      exact Finset.mem_univ _
    exact hn (by simpa using congrArg e hx)

theorem rotation {A Z : Type} [Finite A] (g : A → Z)
    (h : ∀ a, ∃ b, b ≠ a ∧ g b = g a) :
    ∃ s : Equiv.Perm A, (∀ a, s a ≠ a) ∧ ∀ a, g (s a) = g a := by
  have ex (z : Z) : ∃ s : Equiv.Perm {x // g x = z}, ∀ a, s a ≠ a := by
    apply rotate
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,e⟩ := h x
    exact ⟨⟨y,e.trans hx⟩,fun eq => hy (congrArg Subtype.val eq)⟩
  choose s hs using ex
  refine ⟨Equiv.ofFiberEquiv s,?_,Equiv.ofFiberEquiv_map s⟩
  exact fun a ha => hs (g a) ⟨a,rfl⟩ (Subtype.ext ha)

variable {W C D K : Type} {I : W → Type} [Field K] [∀ v, Fintype (I v)]
    (pin : (Σ v, I v) ≃ C × Bool) (f : Input K D I)
    {H : C → Type} [∀ c, Fintype (H c)] (z : ∀ c, H c → D → ℝ)

abbrev Rows (v : W) := {r : I v → D // f v r ≠ 0}

def pull (v : W) (j : I v) (h : H (edge pin v j)) (x : Rows f v) :=
  z (edge pin v j) h (x.1 j)

def Repeated := ∀ v (j : I v) (a : H (edge pin v j)),
  ∃ (k : I v) (b : H (edge pin v k)), k ≠ j ∧ pull pin f z v k b = pull pin f z v j a

theorem cycles_of_repeated
    (inj : ∀ v j, Function.Injective (pull pin f z v j))
    (h : Repeated pin f z) : Cycles pin f z := by
  intro v
  let g := fun a : Tags pin H v => pull pin f z v a.1 a.2
  have occ (a : Tags pin H v) : ∃ b, b ≠ a ∧ g b = g a := by
    obtain ⟨k,b,hk,e⟩ := h v a.1 a.2
    exact ⟨⟨k,b⟩,fun he => hk (congrArg Sigma.fst he),e⟩
  have same (a b : Tags pin H v) (e : g b = g a) (eq : b.1 = a.1) : b = a := by
    rcases a with ⟨j,x⟩
    rcases b with ⟨k,y⟩
    dsimp only at eq
    subst k
    exact congrArg (Sigma.mk j) (inj v j e)
  obtain ⟨s,hs,he⟩ := rotation g occ
  exact ⟨s,fun a ha => hs a (same a _ (he a) ha),
    fun r hr a => congrFun (he a) ⟨r,hr⟩⟩

end Holant.Channel.Filtration.Regular
