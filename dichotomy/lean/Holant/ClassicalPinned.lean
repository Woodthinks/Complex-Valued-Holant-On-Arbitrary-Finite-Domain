import Holant.ClassicalOrdinary

/-! Allow fixed entries of auxiliary classical registers. The fixed
labels belong on the row side of a Gram test, so the original
proportionality and orthogonality conclusions persist. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort

variable {σ I J : Type} {D : σ → Type} [∀ t, Fintype (D t)] (C : Family D)

def Pinned (s : I → σ) (f : Tuple D s → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (t : J → σ) (y : Tuple D t)
    (g : Tuple D (Sum.elim s t) → ℂ), C.has (Sum.elim s t) g ∧ ∀ x, f x = g (pair x y)

theorem pinned_of_has [Fintype I] {s : I → σ} {f : Tuple D s → ℂ} (h : C.has s f) : C.Pinned s f := by
  refine ⟨Empty,inferInstance,Empty.elim,(fun j => nomatch j),f ∘ fst,?_,fun _ => rfl⟩
  exact C.toTables.wired h Sum.inl fst (fun _ => rfl) (fun _ _ => HEq.rfl)

private theorem pinned_mul [Fintype I] {s : I → σ} {f g : Tuple D s → ℂ}
    (hf : C.Pinned s f) (hg : C.Pinned s g) : C.Pinned s (fun x => f x * g x) := by
  obtain ⟨A,_,t,a,F,hF,hfa⟩ := hf
  obtain ⟨B,_,u,b,G,hG,hgb⟩ := hg
  refine ⟨A ⊕ B,inferInstance,Sum.elim t u,pair a b,
    fun z => F (pair (fst z) (fst (snd z))) * G (pair (fst z) (snd (snd z))),?_,?_⟩
  · exact C.mul
      (C.toTables.wired hF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
        (fun z => pair (fst z) (fst (snd z)))
        (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl))
      (C.toTables.wired hG (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
        (fun z => pair (fst z) (snd (snd z)))
        (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl))
  · intro x
    change f x * g x = _
    rw [hfa,hgb]
    rfl

private theorem pinned_pull [Fintype I] [Fintype J] (s : J → σ) (k : I → J)
    {f : Tuple D (s ∘ k) → ℂ} (hf : C.Pinned (s ∘ k) f) :
    C.Pinned s (fun x => f (fun i => x (k i))) := by
  obtain ⟨A,_,t,a,F,hF,hfa⟩ := hf
  refine ⟨A,inferInstance,t,a,fun z => F (pair (fun i => fst z (k i)) (snd z)),?_,?_⟩
  · exact C.toTables.wired hF (Sum.map k id) (fun z => pair (fun i => fst z (k i)) (snd z))
      (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl)
  · intro x
    exact hfa _

private theorem pinned_sum [Fintype I] [DecidableEq I] {s : I → σ}
    {f : Tuple D s → ℂ} (hf : C.Pinned s f) (i : I) :
    C.Pinned s (fun x => ∑ t, f (Function.update x i t)) := by
  obtain ⟨A,_,t,a,F,hF,hfa⟩ := hf
  refine ⟨A,inferInstance,t,a,_,C.sum hF (.inl i),fun x => ?_⟩
  apply Finset.sum_congr rfl
  intro b _
  rw [hfa]
  apply congrArg F
  funext j
  let T : I ⊕ A → Type := fun j => D (Sum.elim s t j)
  let b' : T (Sum.inl i) := b
  change pair (Function.update x i b) a j =
    @Function.update (I ⊕ A) T _ (pair x a) (Sum.inl i) b' j
  rcases j with p | p
  · by_cases he : p = i
    · subst p
      change Function.update x i b i = _
      rw [Function.update_self,Function.update_self]
    · change Function.update x i b p = _
      rw [Function.update_of_ne he,Function.update_of_ne (Sum.inl_injective.ne he)]
      rfl
  · rw [Function.update_of_ne (by simp : Sum.inr p ≠ Sum.inl i)]
    rfl

private theorem pinned_test [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : I → σ} {t : J → σ} {f : Tuple D (Sum.elim s t) → ℂ} (h : C.Pinned (Sum.elim s t) f) :
    Gram.Test (fun x y => f (pair (s := s) (t := t) x y)) := by
  obtain ⟨A,_,u,a,F,hF,he⟩ := h
  let w (z : Tuple D (Sum.elim (Sum.elim s u) t)) :=
    pair (pair (fst (fst z)) (snd z)) (snd (fst z))
  have h' : C.has (Sum.elim (Sum.elim s u) t) (F ∘ w) := by
    apply C.toTables.wired hF (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
      (Sum.inl ∘ Sum.inr)) w
    · rintro ((_ | _) | _) <;> rfl
    · rintro _ ((_ | _) | _) <;> rfl
  apply Gram.test_of_split
  intro x y
  have hf : (fun z => f (pair x z)) = fun z => (F ∘ w) (pair (pair x a) z) := funext fun z => he _
  have hg : (fun z => f (pair y z)) = fun z => (F ∘ w) (pair (pair y a) z) := funext fun z => he _
  change Proportional (fun z => f (pair x z)) (fun z => f (pair y z)) ∨
    gram (fun z => f (pair x z)) (fun z => f (pair y z)) = 0
  rw [hf,hg]
  exact Gram.dichotomy (C.test h') (pair x a) (pair y a)

def withPins : Ordinary D where
  has := C.Pinned
  one s := C.pinned_of_has (C.one s)
  mul := C.pinned_mul
  pull := C.pinned_pull
  sum := C.pinned_sum
  conjugate := by
    intro I _ s f h
    obtain ⟨A,_,t,a,F,hF,he⟩ := h
    exact ⟨A,inferInstance,t,a,_,C.conjugate hF,fun x => congrArg star (he x)⟩
  test := C.pinned_test

theorem pinned_has [Fintype I] {s : I → σ} {f : Tuple D s → ℂ}
    (h : C.Pinned s f) : C.withPins.family.has s f :=
  Interpolation.subset_cone _ h

theorem pinned_product_factor [Fintype I] [Fintype J] {s : I → σ} {t : J → σ}
    {f : Tuple D s → ℂ} {g : Tuple D t → ℂ}
    (h : C.has (Sum.elim s t) (fun z => f (fst z) * g (snd z)))
    (y : Tuple D t) (hy : g y ≠ 0) : C.withPins.family.has s f := by
  have hd : C.Pinned s (fun x => f x * g y) := ⟨J,inferInstance,t,y,_,h,fun _ => rfl⟩
  have hs := Interpolation.cone_smul (C.pinned_has hd) (g y)⁻¹
  have he : (g y)⁻¹ • (fun x => f x * g y) = f := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,mul_comm (f x) (g y),← mul_assoc,inv_mul_cancel₀ hy,one_mul]
  exact he ▸ hs

theorem pinned_of_paired [Fintype I] {s : I → σ} {f : Tuple D s → ℂ}
    (h : C.has (Sum.elim s s) (fun z => f (fst z) * star (f (snd z)))) :
    C.withPins.family.has s f := by
  by_cases hne : ∃ x, f x ≠ 0
  · obtain ⟨y,hy⟩ := hne
    exact C.pinned_product_factor (f := f) (g := star ∘ f) h y (star_ne_zero.mpr hy)
  · have he : f = 0 := funext fun x => not_not.mp (fun hx => hne ⟨x,hx⟩)
    rw [he]
    have h := Interpolation.cone_smul (C.withPins.family.one s) 0
    change 0 ∈ Interpolation.cone {g | C.withPins.has s g}
    simpa only [zero_smul] using h

theorem has_in_withPins [Fintype I] {s : I → σ} {f : Tuple D s → ℂ}
    (h : C.has s f) : C.withPins.family.has s f :=
  C.pinned_has (C.pinned_of_has h)

end Holant.ClassicalSum.Family
