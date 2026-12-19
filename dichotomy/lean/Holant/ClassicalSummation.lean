import Holant.ClassicalCache

/-!
# Exact scalar evaluation from support and row tests

For each intermediate table the correctness proof uses a suitable
Mal'tsev operation on its support and one on its direction relation.
Operations may vary between steps. Neither operation occurs in the
executable evaluator. Each final lookup makes at most one call to the
initial entry routine.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open Learning (Catalog)

variable {ι K : Type} {D : ι → Type} [DecidableEq ι] [Field K] [Fintype ι]
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

def sumAt (i : ι) (f : Row D → K) : Row D → K := partialSum (rows i f)

def eliminate (f : Row D → K) : List ι → Row D → K
  | [] => f
  | i :: is => sumAt i (eliminate f is)

/-- Benchmark sum over the fiber of assignments fixed outside a list. -/
def fiberRows (x : Row D) (is : List ι) : Finset (Row D) :=
  Finset.univ.filter fun y => ∀ j, j ∉ is → y j = x j

theorem mem_fiber {x y : Row D} {l : List ι} :
    y ∈ fiberRows x l ↔ ∀ j, j ∉ l → y j = x j := by
  simp [fiberRows]

theorem fiber_step (x : Row D) (i : ι) (is : List ι) (hi : i ∉ is) (z : D i) :
    fiberRows (Function.update x i z) is =
      (fiberRows x (i :: is)).filter fun y => y i = z := by
  ext y
  rw [Finset.mem_filter,mem_fiber,mem_fiber]
  constructor
  · intro h
    refine ⟨?_,by simpa using h i hi⟩
    intro j hj
    simp only [List.mem_cons,not_or] at hj
    simpa [hj.1] using h j hj.2
  · rintro ⟨h,he⟩ j hj
    by_cases e : j = i
    · subst j; simpa using he
    simpa [e] using h j (by simp [e,hj])

theorem eliminate_fiber (f : Row D → K) (is : List ι) (h : is.Nodup) (x : Row D) :
    eliminate f is x = ∑ y ∈ fiberRows x is, f y := by
  induction is generalizing x with
  | nil =>
    have he : fiberRows x [] = {x} := by
      ext y
      rw [mem_fiber]
      simp [funext_iff]
    simp [eliminate,he]
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp h
    simp only [eliminate,sumAt,partialSum,rows,ih hs,fiber_step x i is hi]
    exact Finset.sum_fiberwise_of_maps_to (g := fun y : Row D => y i)
      (fun _ _ => Finset.mem_univ _) f

theorem eliminate_total (L : Catalog D) (f : Row D → K) (x : Row D) :
    eliminate f L.indices.dedup x = ∑ y, f y := by
  have he : fiberRows x L.indices.dedup = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    exact mem_fiber.mpr fun j hj => False.elim (hj (List.mem_dedup.mpr (L.complete j)))
  rw [eliminate_fiber f _ (List.nodup_dedup _),he]

variable [DecidableEq K] (L : Catalog D)

/-- Closure properties used by the evaluator. -/
structure Admits (E : (Row D → K) → Prop) : Prop where
  closed : ∀ {g}, E g → ∀ i, E (sumAt i g)
  support : ∀ {g}, E g → ∃ m, Stable m (nz g)
  classes : ∀ {g}, E g → ∀ i,
    ∃ m, Congruence m (active (rows i g)) (colorOf (L.values i) (rows i g))

def compute (d : ℕ) (Q : Search D) (f : Row D → K) : List ι → Cache D K
  | [] => Cache.start L d K Q
  | i :: is => Cache.advance L d (compute d Q f is) f i

def evaluate (d : ℕ) (Q : Search D) (f : Row D → K) : K :=
  match Q (Learning.emptyPins D) with
  | none => 0
  | some x => (compute L d Q f L.indices.dedup).entry.run f x

variable {E : (Row D → K) → Prop} {d : ℕ} {Q : Search D} {f : Row D → K}
  (hd : ∀ j, Fintype.card (D j) ≤ d + 1) (hE : Admits L E) (hf : E f) (hq : Searches (nz f) Q)

include hd hE hf hq in
theorem compute_correct (is : List ι) :
    E (eliminate f is) ∧ Cache.Valid L f (eliminate f is) (compute L d Q f is) := by
  induction is with
  | nil =>
    obtain ⟨_,hs⟩ := hE.support hf
    exact ⟨hf,Cache.start_valid L hd hq hs⟩
  | cons i is ih =>
    obtain ⟨_,hc⟩ := hE.classes ih.1 i
    have hn := hE.closed ih.1 i
    obtain ⟨_,hs⟩ := hE.support hn
    exact ⟨hn,Cache.advance_valid L hd ih.2 hc hs⟩

include hd hE hf hq in
theorem evaluate_correct : evaluate L d Q f = ∑ y, f y := by
  unfold evaluate
  cases h : Q (Learning.emptyPins D) with
  | none =>
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_contra hn
    obtain ⟨y,hy⟩ := hq.complete (Learning.emptyPins D) x ⟨hn,fun _ => Or.inl rfl⟩
    simp [h] at hy
  | some x =>
    simpa only [(compute_correct L hd hE hf hq L.indices.dedup).2.entry]
      using eliminate_total L f x

/-- The entire list of local constraints is passed as test and pinning
routines. Operations witnessing simultaneous closure occur only in proofs. -/
def evaluateConjunction {n : ℕ} (d : ℕ) (test : Fin (n+1) → Row D → Bool)
    (qs : Fin (n+1) → Search D) (f : Row D → K) :=
  evaluate L d (Learning.conjunction d L test qs) f

include hd hE hf in
theorem conjunction_sum {n : ℕ} {R : Fin (n+1) → Set (Row D)} {m : Malcev D}
    {test : Fin (n+1) → Row D → Bool} {qs : Fin (n+1) → Search D}
    (ht : ∀ i, Learning.Decides (R i) (test i)) (hs : ∀ i, Searches (R i) (qs i))
    (hm : ∀ i, Stable m (R i)) (he : Learning.allOf R = nz f) :
    evaluateConjunction L d test qs f = ∑ y, f y := by
  have hh := Learning.conjunction_correct d L ht hs hm (fun _ => Learning.ambient hd _)
  rw [he] at hh
  exact evaluate_correct L hd hE hf hh

end Holant.ClassicalSum

