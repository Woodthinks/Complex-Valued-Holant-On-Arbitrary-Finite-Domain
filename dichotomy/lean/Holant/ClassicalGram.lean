import Holant.ClassicalTyped

/-!
# Single-coordinate Gram tests

A single extra wire realizes a row, with the original position left
free. Two copies sharing this wire realize the conjugate Gram table.
Its support indicator belongs to the integral family even when the
Gram values themselves are not in the chosen coefficient order.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Transitions
open scoped Classical

variable {σ I J A : Type} {D : σ → Type} [CommRing A] [∀ t, Fintype (D t)]

attribute [local instance] tupleSort

namespace Family

variable (C : Family D) [Fintype I] [DecidableEq I] {s : I → σ}
  {f : Tuple D s → ℂ}

theorem replace [Fintype J] {t : J → σ} (hf : C.has s f) (i : I) (j : J)
    (k : I → J) (h : ∀ x, t (k x) = s x)
    (old : Tuple D t → Tuple D s) (hold : ∀ p x, HEq (old p x) (p (k x)))
    (value : Tuple D t → D (s i)) (ht : t j = s i) (hv : ∀ p, HEq (value p) (p j)) :
    C.has t (fun p => rows i f (old p) (value p)) := by
  apply C.toTables.wired hf (fun x => if x = i then j else k x)
    (fun p => Function.update (old p) i (value p))
  · intro x
    by_cases e : x = i <;> simp [e,h,ht]
  · intro p x
    have he {u v : J} (e : u = v) : HEq (p u) (p v) := by subst v; rfl
    by_cases e : x = i
    · subst x
      rw [Function.update_self]
      exact (hv p).trans (he (by simp))
    rw [Function.update_of_ne e]
    exact (hold p x).trans (he (by simp [e]))

def extra (s : I → σ) (i : I) : I ⊕ Unit → σ := Sum.elim s (fun _ => s i)

def readSlot (i : I) (p : Tuple D (extra s i)) : Tuple D s × D (s i) :=
  (fst p,p (.inr ()))

theorem lifted (hf : C.has s f) (i : I) :
    C.has (extra s i) (Function.uncurry (rows i f) ∘ readSlot i) :=
  C.replace (t := extra s i) hf i (.inr ()) Sum.inl (fun _ => rfl)
    fst (fun _ _ => HEq.rfl) (fun p => p (.inr ())) rfl (fun _ => HEq.rfl)

theorem cone_rows (hf : C.has s f) (i : I) : ConeGram (rows i f) := by
  intro g hg
  have h := C.cone (C.lifted hf i) (hg.precompose (readSlot i))
  have ht := C.test (s := s) (t := fun _ : Unit => s i) h
  let b := fun x (y : Unit → D (s i)) => g x (y ())
  have he (x y : Tuple D s) : gram (b x) (b y) = gram (g x) (g y) := by
    apply Fintype.sum_equiv (Equiv.funUnique Unit (D (s i)))
    intro _
    rfl
  change Tested (fun x y => Complex.normSq (gram (b x) (b y))) at ht
  simp only [he] at ht
  exact ht

theorem gram_has (hf : C.has s f) (i : I) :
    C.has (Sum.elim s s) (fun p => gram (rows i f (fst p)) (rows i f (snd p))) := by
  have h1 : C.has (Sum.elim s s) (fun p => f (fst p)) :=
    C.pull (Sum.elim s s) Sum.inl hf
  have h2 : C.has (Sum.elim s s) (fun p => rows i f (snd p) (fst p i)) :=
    C.replace (t := Sum.elim s s) hf i (.inl i) Sum.inr (fun _ => rfl)
      snd (fun _ _ => HEq.rfl) (fun p => fst p i) rfl (fun _ => HEq.rfl)
  have h := C.sum (C.mul h2 (C.conjugate h1)) (Sum.inl i)
  refine Eq.mp ?_ h
  apply congrArg (C.has (Sum.elim s s))
  funext p
  apply Finset.sum_congr rfl
  intro z _
  have he : fst (Function.update p (Sum.inl i) z) = Function.update (fst p) i z := by
    funext j
    by_cases e : j = i
    · subst j
      simp only [fst,Function.update_self]
      exact (Function.update_self (β := D ∘ s) i z (fst p)).symm
    simp only [fst,Function.update_of_ne ((Sum.inl_injective (β := I)).ne e)]
    exact (Function.update_of_ne e z (fst p)).symm
  have he' : snd (Function.update p (Sum.inl i) z) = snd p := by
    funext j
    simp [snd]
    rfl
  simp only [he,he',rows]
  have hh : Function.update (fst p) i z i = z := Function.update_self (β := D ∘ s) i z (fst p)
  rw [hh]

theorem gram_indicator (φ : A →+* ℂ) (hf : C.has s f) (i : I) :
    (C.integral φ).has (Sum.elim s s) (fun p =>
      if gram (rows i f (fst p)) (rows i f (snd p)) ≠ 0 then 1 else 0) := by
  have h := C.indicator (C.gram_has hf i)
  change C.has _ (φ ∘ _)
  simpa only [Function.comp_def,apply_ite,map_zero,map_one] using h

end Family

end Holant.ClassicalSum

