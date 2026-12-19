import Holant.ClassicalSupports
import Holant.ClassicalSummation
import Holant.ClassicalDeformation

/-!
# Classical tables and typed wiring

A complex family is closed under entrywise multiplication, relabelling,
summation, conjugation and the algebraic closure of its positive powers.
The only positivity hypothesis is the matched test on the squared norm
of a Gram table for every split into two blocks. All integral families
in this file are inverse images of the complex family.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Transitions
open scoped Classical

variable {σ I J A : Type} {D : σ → Type} [CommRing A] [∀ t, Fintype (D t)]

/-- A type-preserving wiring can be specified pointwise. -/
theorem Tables.wired (T : Tables A D) [Fintype I] [Fintype J] {s : I → σ} {t : J → σ}
    {f : Tuple D s → A} (hf : T.has s f) (k : I → J)
    (w : Tuple D t → Tuple D s) (ht : ∀ i, t (k i) = s i)
    (hw : ∀ x i, HEq (w x i) (x (k i))) : T.has t (f ∘ w) := by
  have he : t ∘ k = s := funext ht
  subst s
  have hh : w = fun x i => x (k i) := funext fun x => funext fun i => eq_of_heq (hw x i)
  rw [hh]
  exact T.pull t k hf

section Pairs

omit [∀ t, Fintype (D t)]

def pair {s : I → σ} {t : J → σ} (x : Tuple D s) (y : Tuple D t) :
    Tuple D (Sum.elim s t)
  | .inl i => x i
  | .inr j => y j

def fst {s : I → σ} {t : J → σ} (p : Tuple D (Sum.elim s t)) : Tuple D s :=
  fun i => p (.inl i)

def snd {s : I → σ} {t : J → σ} (p : Tuple D (Sum.elim s t)) : Tuple D t :=
  fun j => p (.inr j)

@[simp] theorem fst_pair {s : I → σ} {t : J → σ} (x : Tuple D s) (y : Tuple D t) :
    fst (pair x y) = x := rfl

@[simp] theorem snd_pair {s : I → σ} {t : J → σ} (x : Tuple D s) (y : Tuple D t) :
    snd (pair x y) = y := rfl

@[simp] theorem pair_fst_snd {s : I → σ} {t : J → σ} (p : Tuple D (Sum.elim s t)) :
    pair (fst p) (snd p) = p := by
  funext i
  cases i <;> rfl

end Pairs

theorem PowerClosure.precompose {f g : I → ℂ} (h : PowerClosure f g) (k : J → I) :
    PowerClosure (f ∘ k) (g ∘ k) := by
  intro p hp
  rw [← MvPolynomial.eval_rename]
  apply h
  intro n hn
  rw [MvPolynomial.eval_rename]
  exact hp n hn

local instance tupleSort (s : I → σ) (i : I) :
    Fintype ((D ∘ s) i) := inferInstanceAs (Fintype (D (s i)))

/-- In a registered system the split test is obtained from the density
of two copies, joined on the second block and multiplied by its dual. -/
structure Family (D : σ → Type) [∀ t, Fintype (D t)] extends Tables ℂ D where
  conjugate : ∀ {I : Type} [Fintype I] {s : I → σ} {f}, has s f →
    has s (fun x => star (f x))
  cone : ∀ {I : Type} [Fintype I] {s : I → σ} {f g}, has s f → PowerClosure f g → has s g
  test : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : I → σ} {t : J → σ} {f}, has (Sum.elim s t) f →
    Gram.Test (fun x y => f (pair (s := s) (t := t) x y))

namespace Family

variable (C : Family D) (φ : A →+* ℂ)

def integral : Tables A D where
  has s f := C.has s (φ ∘ f)
  one s := by simpa [Function.comp_def] using C.one s
  mul hf hg := by simpa only [Function.comp_def,map_mul] using C.mul hf hg
  pull t k _ hf := C.pull t k hf
  sum hf i := by simpa only [Function.comp_def,map_sum] using C.sum hf i

def mask : ℂ →*₀ ℂ where
  toFun z := if z = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy]

variable [Fintype I] {s : I → σ}

theorem indicator {f : Tuple D s → ℂ} (hf : C.has s f) :
    C.has s (fun x => if f x ≠ 0 then 1 else 0) := by
  have h := C.cone hf (powerClosure_of_multiplicative (RingHom.id ℂ) (fun _ _ h => h) f mask)
  simpa [mask,Function.comp_def] using h

def splice {s : I → σ} (B : Set I) (x y : Tuple D s) : Tuple D s :=
  fun i => if i ∈ B then x i else y i

theorem splice_has {f : Tuple D s → ℂ} (hf : C.has s f) (B : Set I) :
    C.has (Sum.elim s s) (fun p => f (splice B (fst p) (snd p))) := by
  apply C.toTables.wired hf (fun i => if i ∈ B then Sum.inl i else Sum.inr i)
    (fun p => splice B (fst p) (snd p))
  · intro i
    by_cases hi : i ∈ B <;> simp [hi]
  · intro x i
    have hx {j k : I ⊕ I} (e : j = k) : HEq (x j) (x k) := by subst k; rfl
    by_cases hi : i ∈ B <;> simp [splice,hi,fst,snd] <;> apply hx <;> simp [hi]

theorem splice_powered [DecidableEq I] {f : Tuple D s → ℂ} (hf : C.has s f) (B : Set I) :
    Powered (fun x y => f (splice B x y)) := by
  intro n _ _
  have h := C.test (s := s) (t := s) (C.toTables.powers (C.splice_has hf B) n)
  simp only [fst_pair,snd_pair] at h
  exact h

theorem rectangles (hφ : Function.Injective φ) : (C.integral φ).RectangularTables := by
  intro I _ s f hf B x y z _hx hy hz hxy hyz
  let F := fun u v => φ (f (splice B u v))
  have he (u : Tuple D s) : splice B u u = u := by funext; simp [splice]
  have h1 : splice B x y = y := by
    funext i
    by_cases hi : i ∈ B
    · simp [splice,hi,hxy i hi]
    simp [splice,hi]
  have h2 : splice B z y = z := by
    funext i
    by_cases hi : i ∈ B
    · simp [splice,hi]
    simp [splice,hi,hyz i hi]
  have unit {u : Tuple D s} (h : f u ≠ 0) : φ (f u) ≠ 0 :=
    fun e => h (hφ (e.trans (map_zero φ).symm))
  have hpow : Powered F := C.splice_powered hf B
  obtain ⟨n,hn,_,hc⟩ := powered_rows hpow (x := x) (y := z)
    ⟨y,by simpa only [F,h1] using unit hy,by simpa only [F,h2] using unit hz⟩
  refine ⟨splice B z x, fun i hi => by simp [splice,hi],
    fun i hi => by simp [splice,show i ∉ B from hi],n,hn.ne',?_⟩
  apply hφ
  rw [map_pow,map_pow,map_mul,map_mul,mul_comm (φ (f y))]
  simpa only [F,he,h1,h2] using hc x y

end Family

end Holant.ClassicalSum

