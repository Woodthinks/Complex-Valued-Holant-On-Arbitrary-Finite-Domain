import Holant.ClassicalProblem

/-!
# Greedy enlargement of a fork

Two queries test agreement on any selected coordinates. The first
completion may be chosen arbitrarily by rectangularity. Starting with a
prefix, the greedy pass obtains a maximal agreement set. Each remaining
coordinate then has a strictly smaller fiber over every fixed prefix.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε : Type} {D : ι → Type} [DecidableEq ι]
  {B : ε → Prop} {Q : Oracle ε D} {S : Set (Row D)} {m : Malcev D}
  {x y : Row D} {i j : ι} {a b : D i} {A : Finset ι}

def onSet (A : Finset ι) (x : Row D) : Pins D :=
  fun j => if j ∈ A then some (x j) else none

def onlyAt (i : ι) (a : D i) : Pins D := Function.update (emptyPins D) i (some a)

def prescribe (A : Finset ι) (x : Row D) (i : ι) (b : D i) : Pins D :=
  Function.update (onSet A x) i (some b)

theorem meets_set : Meets (onSet A x) y ↔ Agree A y x := by
  constructor
  · intro h j hj
    have he := h j
    simpa [onSet,show j ∈ A from hj,eq_comm] using he
  · intro h j
    by_cases hj : j ∈ A
    · exact Or.inr (by simp [onSet,hj,h j hj])
    · exact Or.inl (by simp [onSet,hj])

theorem meets_at : Meets (onlyAt i a) x ↔ x i = a := by
  constructor
  · intro h
    have he := h i
    simpa [onlyAt,eq_comm] using he
  · intro h j
    by_cases he : j = i
    · subst j
      exact Or.inr (by simp [onlyAt,h])
    · exact Or.inl (by simp [onlyAt,he,emptyPins])

theorem meets_prescribe (hi : i ∉ A) :
    Meets (prescribe A x i b) y ↔ Agree A y x ∧ y i = b := by
  constructor
  · intro h
    constructor
    · intro j hj
      have hn : j ≠ i := fun he => hi (he ▸ hj)
      have he := h j
      simpa [prescribe,hn,onSet,show j ∈ A from hj,eq_comm] using he
    · simpa [prescribe,eq_comm] using h i
  · rintro ⟨h,he⟩ j
    by_cases hj : j = i
    · subst j
      exact Or.inr (by simp [prescribe,he])
    simpa only [prescribe,Function.update_of_ne hj] using (meets_set.mpr h) j

def Feasible (S : Set (Row D)) (A : Finset ι) (i : ι) (a b : D i) :=
  ∃ u ∈ S, ∃ v ∈ S, Agree A u v ∧ u i = a ∧ v i = b

structure Pair (D : ι → Type) where
  fixed : Finset ι
  u : Row D
  v : Row D

structure Fits (S : Set (Row D)) (i : ι) (a b : D i) (p : Pair D) : Prop where
  free : i ∉ p.fixed
  left : p.u ∈ S
  right : p.v ∈ S
  agree : Agree p.fixed p.u p.v
  source : p.u i = a
  target : p.v i = b

structure TestedPair (S : Set (Row D)) (A : Finset ι) (i : ι) (a b : D i)
    (q : Option (Pair D)) : Prop where
  valid : ∀ p, q = some p → p.fixed = A ∧ Fits S i a b p
  complete : Feasible S A i a b → ∃ p, q = some p

def agreePair (Q : Oracle ε D) (A : Finset ι) (i : ι) (a b : D i) :
    Except ε (Option (Pair D)) :=
  (Q.ask (onlyAt i a)).bind fun u =>
    match u with
    | none => .ok none
    | some s => (Q.ask (prescribe A s i b)).bind fun v =>
      .ok (v.map (fun t => ⟨A,s,t⟩))

theorem agreePair_correct (h : Correct B S Q) (hs : Stable m S) (hi : i ∉ A) (a b : D i) :
    Holds B (TestedPair S A i a b) (agreePair Q A i a b) := by
  unfold agreePair
  apply (h.ask _).bind
  intro u hu
  cases u with
  | none =>
    refine ⟨by simp,?_⟩
    rintro ⟨x,hx,_,_,_,ha,_⟩
    obtain ⟨_,he⟩ := hu.complete ⟨x,hx,meets_at.mpr ha⟩
    contradiction
  | some s =>
    obtain ⟨hS,hsa⟩ := hu.sound s rfl
    have ha := meets_at.mp hsa
    apply (h.ask (prescribe A s i b)).bind
    intro q hq
    constructor
    · intro p hp
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨hT,hb⟩ := hq.sound t ht
      obtain ⟨he,htb⟩ := (meets_prescribe hi).mp hb
      exact ⟨rfl,hi,hS,hT,fun j hj => (he j hj).symm,ha,htb⟩
    · rintro ⟨x,hx,y,hy,hxy,hx',hy'⟩
      have hgood : Meets (prescribe A s i b) (mix m s x y) := by
        apply (meets_prescribe hi).mpr
        constructor
        · intro j hj
          unfold mix
          rw [hxy j hj,m.right]
        · unfold mix
          rw [ha,hx',m.left,hy']
      obtain ⟨t,ht⟩ := hq.complete ⟨_,hs hS hx hy,hgood⟩
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨t,ht,rfl⟩⟩

def grow (Q : Oracle ε D) (i : ι) (a b : D i) :
    Pair D → List ι → Except ε (Pair D)
  | p, [] => .ok p
  | p, j :: js =>
    if j = i then grow Q i a b p js
    else (agreePair Q (insert j p.fixed) i a b).bind fun q =>
      grow Q i a b (q.getD p) js

structure Enlarged (S : Set (Row D)) (i : ι) (a b : D i)
    (A : Finset ι) (js : List ι) (p : Pair D) : Prop where
  fits : Fits S i a b p
  extendsSet : A ⊆ p.fixed
  maximal : ∀ j ∈ js, j ≠ i → j ∉ p.fixed → ¬ Feasible S (insert j p.fixed) i a b

theorem grow_correct (h : Correct B S Q) (hs : Stable m S)
    {p : Pair D} (hp : Fits S i a b p) (js : List ι) :
    Holds B (Enlarged S i a b p.fixed js) (grow Q i a b p js) := by
  induction js generalizing p with
  | nil => exact ⟨hp,Finset.Subset.refl _,by simp⟩
  | cons j js ih =>
    rw [grow]
    by_cases he : j = i
    · rw [ite_eq_left he]
      apply (ih hp).mono
      rintro q ⟨hf,hg,hh⟩
      refine ⟨hf,hg,?_⟩
      intro t ht hn
      rcases List.mem_cons.mp ht with rfl|ht
      · contradiction
      exact hh t ht hn
    rw [ite_eq_right he]
    have hi : i ∉ insert j p.fixed := by simp [Ne.symm he,hp.free]
    apply (agreePair_correct h hs hi a b).bind
    intro q hq
    cases q with
    | none =>
      apply (ih hp).mono
      intro w hw
      refine ⟨hw.fits,hw.extendsSet,?_⟩
      intro t ht hn hf
      rcases List.mem_cons.mp ht with rfl|ht
      · rintro ⟨u,hu,v,hv,hp',ha,hb⟩
        have hsub : insert t p.fixed ⊆ insert t w.fixed :=
          Finset.insert_subset_insert t hw.extendsSet
        obtain ⟨_,h'⟩ := hq.complete ⟨u,hu,v,hv,fun j hj => hp' j (hsub hj),ha,hb⟩
        contradiction
      exact hw.maximal t ht hn hf
    | some q =>
      obtain ⟨he',hv⟩ := hq.valid q rfl
      apply (ih hv).mono
      intro w hw
      have hsub := hw.extendsSet
      rw [he'] at hsub
      refine ⟨hw.fits,Finset.Subset.trans (Finset.subset_insert _ _) hsub,?_⟩
      intro t ht hn hf
      rcases List.mem_cons.mp ht with rfl|ht
      · exact False.elim (hf (hsub (Finset.mem_insert_self ..)))
      exact hw.maximal t ht hn hf

/-- A witness maximal on all other coordinates. -/
structure MaxFork (S : Set (Row D)) (i : ι) (a b : D i) (p : Pair D)
    : Prop extends Fits S i a b p where
  maximal : ∀ j ≠ i, j ∉ p.fixed → ¬ Feasible S (insert j p.fixed) i a b

theorem disjoint_values {p : Pair D} (h : MaxFork S i a b p) (hs : Stable m S)
    (hj : j ≠ i) (hj' : j ∉ p.fixed) (z : Row D) :
    ¬(p.u j ∈ fiber S (insert i (p.fixed : Set ι)) z j ∧
      p.v j ∈ fiber S (insert i (p.fixed : Set ι)) z j) := by
  rintro ⟨hu,hv⟩
  have self : p.v j ∈ fiber S (insert i (p.fixed : Set ι)) p.v j :=
    ⟨p.v,⟨h.right,fun _ _ => rfl⟩,rfl⟩
  rw [fibers_equal_of_overlap hs hv self] at hu
  obtain ⟨w,hw,hwj⟩ := hu
  refine h.maximal j hj hj' ⟨p.u,h.left,w,hw.1,?_,h.source,
    (hw.2 i (Set.mem_insert _ _)).trans h.target⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl|hk
  · exact hwj.symm
  · exact (h.agree k hk).trans (hw.2 k (Set.mem_insert_of_mem _ hk)).symm

theorem fiber_width [DecidableEq (D j)] {p : Pair D} (h : MaxFork S i a b p)
    (hs : Stable m S) (hj : j ≠ i) (hj' : j ∉ p.fixed) {d : ℕ}
    (hn : Narrow S (d+1)) (z : Row D) :
    ∃ W : Finset (D j), W.card ≤ d ∧
      ∀ c ∈ fiber S (insert i (p.fixed : Set ι)) z j, c ∈ W := by
  obtain ⟨A,hA,hAll⟩ := hn j
  have hjz : ∃ c ∈ A, c ∉ fiber S (insert i (p.fixed : Set ι)) z j := by
    by_contra! h'
    exact disjoint_values h hs hj hj' z ⟨h' _ (hAll _ h.left),h' _ (hAll _ h.right)⟩
  obtain ⟨c,hc,hc'⟩ := hjz
  refine ⟨A.erase c,?_,?_⟩
  · exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hc).trans_le hA)
  · intro x hx
    have hac : x ≠ c := fun he => hc' (he ▸ hx)
    obtain ⟨u,hu,rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨hac,hAll u hu.1⟩

end Learning

end Holant.ClassicalSum

