import Holant.QuadraticMixedPhase

/-!
# Typed line coefficients in a residue field

The phase solver and the line tests both read local kets. Their agreement
on nonvanishing uses the dual only in the correctness proof.
-/

set_option autoImplicit false

namespace Holant.Quadratic

namespace Mixed

attribute [local instance] portFinite portGroup

variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D B : Fin n → Type} {K : Type} [Field K] [∀ e, AddCommGroup (D e)]
  [∀ e, AddCommGroup (B e)] [∀ e, Fintype (D e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (D e)]

local instance portDecidable (a : Fin v) (j : Fin (r a)) : DecidableEq (Port p D a j) :=
  inferInstanceAs (DecidableEq (D (p ⟨a,j⟩).1))

abbrev Label (D B : Fin n → Type) := ∀ e, D e × B e

def shift (s : Label D B) (a : Fin v) : State p D a := fun j => (s (p ⟨a,j⟩).1).1

def frequency (s : Label D B) (a : Fin v) : State p B a := fun j =>
  let k := p ⟨a,j⟩
  if k.2 then -(s k.1).2 else (s k.1).2

variable (P : ∀ e, Characters (D e) (B e) K)
  (C : ∀ a, Characters (State p D a) (State p B a) K)

def Compatible : Prop :=
  ∀ a b x, (C a).val b x = ∏ j, (P (p ⟨a,j⟩).1).val (b j) (x j)

variable (hc : Compatible p P C) (s : Label D B) (a : Fin v)

include hc in
theorem line_action (x : Layers p D a) :
    (∏ j, wire (fun e => (P e).resolution) s (p ⟨a,j⟩) (x j)) =
      if first p x = second p x + shift p s a
      then (C a).val (frequency p s a) (second p x) else 0 := by
  rw [hc]
  have he (j : Fin (r a)) :
      wire (fun e => (P e).resolution) s (p ⟨a,j⟩) (x j) =
        if (x j).1 = (x j).2 + shift p s a j then
          (P (p ⟨a,j⟩).1).val (frequency p s a j) (x j).2 else 0 := by
    unfold wire
    simp only [Characters.resolution,Characters.line,shift,frequency]
    cases (p ⟨a,j⟩).2 <;>
      simp only [Bool.false_eq_true,↓reduceIte,Characters.neg_left]
  simp only [he,Finset.prod_ite_zero,Finset.mem_univ,true_implies,first,second,
    funext_iff,Pi.add_apply]

variable (ket dual : ∀ a, State p D a → K)

include hc in
theorem observable_eq :
    observable p ket dual (fun e => (P e).resolution) s a =
      (C a).expectation (ket a) (dual a) (shift p s a) (frequency p s a) := by
  let F : State p D a → Layers p D a := fun x j => ((x + shift p s a) j,x j)
  have hi : Function.Injective F := by
    intro x y h
    exact funext fun j => congrArg Prod.snd (congrFun h j)
  unfold observable Characters.expectation
  symm
  refine Fintype.sum_of_injective F hi _ _ ?_ ?_
  · intro x hx
    have hn : first p x ≠ second p x + shift p s a := by
      intro h
      apply hx
      refine ⟨second p x,?_⟩
      funext j
      exact Prod.ext (congrFun h.symm j) rfl
    rw [line_action p P C hc s a]
    simp only [hn,↓reduceIte,mul_zero]
  · intro x
    rw [line_action p P C hc s a,localEntry]
    have h1 : first p (F x) = x + shift p s a := rfl
    have h2 : second p (F x) = x := rfl
    rw [h1,h2]
    simp only [↓reduceIte]
    ac_rfl

variable [DecidableEq K] (views : ∀ a, List (State p D a)) (cover : ∀ a x, x ∈ views a)

def lineEntry (s : Label D B) : K :=
  ∏ a, (C a).readLine (ket a) (shift p s a) (frequency p s a) (views a)

include hc cover in
theorem lineEntry_correct (hn : ∀ a, (∑ x, dual a x * ket a x) = 1)
    (he : ∀ a, (C a).Eigenlines (ket a) (dual a)) :
    lineEntry p C ket views s = ∏ a, observable p ket dual (fun e => (P e).resolution) s a := by
  unfold lineEntry
  apply Finset.prod_congr rfl
  intro a _
  rw [observable_eq p P C hc]
  exact Characters.readLine_correct _ _ _ _ _ (hn _) _ (cover _) (he _)

include hc cover in
theorem lineEntry_detects (hn : ∀ a, (∑ x, dual a x * ket a x) = 1)
    (he : ∀ a, (C a).Eigenlines (ket a) (dual a))
    (hD : ∀ e, (Fintype.card (D e) : K) ≠ 0)
    (hB : ∀ e, (Fintype.card (B e) : K) ≠ 0)
    (hk : ∀ a, ∃ y, Chart (ket a) y) (hp : ∀ a, Paired (ket a) (dual a)) :
    (∑ s, lineEntry p C ket views s) ≠ 0 ↔ eval p ket ≠ 0 := by
  simp_rw [lineEntry_correct p P C hc _ ket dual views cover hn he]
  exact detects p ket dual (fun e => (P e).resolution) hD hB hk hp

variable {R : Type} [CommRing R] (ρ : R →+* K)
  (M : ∀ a, Model R (State p D a) (State p B a))
  (hB : ∀ a, (Fintype.card (State p B a) : K) ≠ 0)

include cover in
theorem reduced_detects (hD : ∀ e, (Fintype.card (D e) : K) ≠ 0)
    (hs : ∀ e, (Fintype.card (B e) : K) ≠ 0)
    (hm : Compatible p P (fun a => (M a).reduced ρ (hB a))) :
    (∑ s, lineEntry p (fun a => (M a).reduced ρ (hB a))
      (fun a => ρ ∘ (M a).ket) views s) ≠ 0 ↔
      eval p (fun a => ρ ∘ (M a).ket) ≠ 0 := by
  have hn (a : Fin v) : (∑ x, (ρ ∘ (M a).dual) x * (ρ ∘ (M a).ket) x) = 1 := by
    simpa only [Function.comp_apply,map_sum,map_mul,map_one] using congrArg ρ (M a).normalization
  exact lineEntry_detects p P _ hm _ _ views cover hn
    (fun a => (M a).reduced_eigenlines ρ (hB a)) hD hs
    (fun a => (M a).has_chart ρ (hB a)) (fun a => (M a).paired ρ)

end Mixed

end Holant.Quadratic

