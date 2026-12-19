import Holant.ClassicalSummation

/-!
# Bounded-scope support queries

Enumeration is confined to the listed positions. Each tentative
assignment is extended with the requested pins and arbitrary defaults
on the other coordinates. Repeated positions are allowed.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open Learning (Catalog)

variable {I K : Type} {D : I → Type}

structure Constraint (D : I → Type) where
  test : Row D → Bool
  query : Search D

namespace Constraint

def rel (c : Constraint D) := {x | c.test x = true}

def Sound (c : Constraint D) := Searches c.rel c.query

def fill (p : Pins D) (x : Row D) : Row D := fun i => (p i).getD (x i)

theorem fill_meets (p : Pins D) (x : Row D) : Meets p (fill p x) := by
  intro i
  cases hp : p i
  · exact Or.inl rfl
  right
  simp [fill,hp]

def universal (z : Row D) : Constraint D := ⟨fun _ => true,fun p => some (fill p z)⟩

theorem universal_sound (z : Row D) : (universal z).Sound := by
  constructor
  · intro p x h
    cases Option.some.inj h
    exact ⟨rfl,fill_meets _ _⟩
  exact fun p _ _ => ⟨_,rfl⟩

variable [DecidableEq I] (L : Catalog D) (z : Row D)

def choices : List I → List (Row D)
  | [] => [z]
  | i :: is => (L.values i).flatMap fun a =>
    (choices is).map fun x => Function.update x i a

theorem choices_cover (is : List I) (x : Row D) :
    ∃ y ∈ choices L z is, ∀ i ∈ is, y i = x i := by
  induction is with
  | nil => exact ⟨z,List.mem_cons_self,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons i is ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨Function.update y i (x i),List.mem_flatMap.mpr
      ⟨x i,L.full i _,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
    intro j hj
    by_cases h : j = i
    · subst j; simp
    rw [Function.update_of_ne h]
    exact he _ ((List.mem_cons.mp hj).resolve_left h)

theorem choices_size {b : ℕ} (hb : ∀ i, (L.values i).length ≤ b) (is : List I) :
    (choices L z is).length ≤ b ^ is.length := by
  induction is with
  | nil => simp [choices]
  | cons i is ih =>
    simp only [choices,List.length_flatMap,List.length_map,List.length_cons,pow_succ]
    simpa [List.map_const',Nat.mul_comm] using Nat.mul_le_mul (hb i) ih

def bounded (is : List I) (test : Row D → Bool) : Constraint D :=
  ⟨test,fun p => ((choices L z is).map (fill p)).find? test⟩

def Depends (is : List I) (test : Row D → Bool) :=
  ∀ x y, (∀ i ∈ is, x i = y i) → test x = test y

theorem bounded_sound {is : List I} {test : Row D → Bool} (h : Depends is test) :
    (bounded L z is test).Sound := by
  constructor
  · intro p x hx
    have hx' : ((choices L z is).map (fill p)).find? test = some x := hx
    refine ⟨List.find?_some hx',?_⟩
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hx')
    exact fill_meets _ _
  · rintro p x ⟨hx,hp⟩
    obtain ⟨y,hy,he⟩ := choices_cover L z is x
    have hf : test (fill p y) = true := by
      refine (h _ x ?_).trans hx
      intro i hi
      rcases hp i with hn|hv
      · simp [fill,hn,he i hi]
      simp [fill,hv]
    change ∃ w, ((choices L z is).map (fill p)).find? test = some w
    cases hw : ((choices L z is).map (fill p)).find? test with
    | some w => exact ⟨w,rfl⟩
    | none =>
      have ht := List.find?_eq_none.mp hw (fill p y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
      simp [hf] at ht

variable [Fintype I] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def view (c : Cache D K) : Constraint D :=
  let Q := Learning.offline L c.support
  ⟨membership Q,Q⟩

theorem view_rel [Field K] [DecidableEq K] {c : Cache D K} {f g : Row D → K}
    (h : Cache.Valid L f g c) : (view L c).rel = nz g := by
  ext x
  exact membership_correct h.search x

theorem view_sound [Field K] [DecidableEq K] {c : Cache D K} {f g : Row D → K}
    (h : Cache.Valid L f g c) : (view L c).Sound := by
  unfold Sound
  rw [view_rel L h]
  exact h.search

variable {n : ℕ}

def joinAll (d : ℕ) (c : Fin (n+1) → Constraint D) : Search D :=
  Learning.conjunction d L (fun i => (c i).test) (fun i => (c i).query)

theorem joinAll_correct {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d+1)
    {c : Fin (n+1) → Constraint D} {m : Malcev D}
    (hc : ∀ i, (c i).Sound) (hm : ∀ i, Stable m (c i).rel) :
    Searches {x | ∀ i, (c i).test x = true} (joinAll L d c) :=
  Learning.conjunction_correct d L (fun _ _ => Iff.rfl) hc hm (fun _ => Learning.ambient hd _)

def withBase (base : Constraint D) (localTests : Fin n → Constraint D) :
    Fin (n+1) → Constraint D := Fin.cases base localTests

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem withBase_iff {base : Constraint D} {c : Fin n → Constraint D} (x : Row D) :
    (∀ i, (withBase base c i).test x = true) ↔
      base.test x = true ∧ ∀ i, (c i).test x = true := by
  simp [Fin.forall_fin_succ,withBase]

end Constraint

end Holant.ClassicalSum

