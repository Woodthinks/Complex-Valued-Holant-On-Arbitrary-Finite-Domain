import Holant.ClassicalQueries
import Mathlib.Data.List.FinRange

/-!
# Typed implicit constraints

A local constraint has a membership test and a pinning routine. The error
type allows a query to expose a failed sample at an earlier equality
stage. The width counts values that can occur, not unused alphabet symbols.
The same interface therefore applies to smaller fibers of the original
sorts. Each relation is regarded as a cylinder on the common row space.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι α ε : Type} {D : ι → Type}

structure Catalog (D : ι → Type) where
  indices : List ι
  values : ∀ i, List (D i)
  complete : ∀ i, i ∈ indices
  full : ∀ i a, a ∈ values i

namespace Catalog

variable (L : Catalog D)

def keys : List (Key D) :=
  L.indices.flatMap fun i =>
    (L.values i).flatMap fun a => (L.values i).map fun b => ⟨i,a,b⟩

theorem keys_complete (k : Key D) : k ∈ L.keys := by
  obtain ⟨i,a,b⟩ := k
  exact List.mem_flatMap.mpr ⟨i,L.complete i,List.mem_flatMap.mpr
    ⟨a,L.full i a,List.mem_map.mpr ⟨b,L.full i b,rfl⟩⟩⟩

def entries : Catalog (Entry D) where
  indices := L.indices.flatMap fun i => (L.values i).map fun a => ⟨i,a⟩
  values p := L.values p.1
  complete := by
    rintro ⟨i,a⟩
    exact List.mem_flatMap.mpr ⟨i,L.complete i,List.mem_map.mpr ⟨a,L.full i a,rfl⟩⟩
  full p := L.full p.1

def copies (n : ℕ) : Catalog (fun p : Fin n × ι => D p.2) where
  indices := (List.finRange n).flatMap fun k => L.indices.map fun i => (k,i)
  values p := L.values p.2
  complete := by
    rintro ⟨k,i⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange k,List.mem_map.mpr ⟨i,L.complete i,rfl⟩⟩
  full p := L.full p.2

variable [DecidableEq ι] [Fintype ι]

theorem count : L.indices.dedup.length = Fintype.card ι := by
  have h : L.indices.dedup.toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun i => List.mem_toFinset.mpr (List.mem_dedup.mpr (L.complete i)))
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),h,Finset.card_univ]

def order : OrderOf ι where
  toFun i := ⟨L.indices.dedup.idxOf i,by
    rw [← L.count]
    exact List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr (L.complete _))⟩
  invFun j := L.indices.dedup.get ⟨j.val,L.count.symm ▸ j.isLt⟩
  left_inv i := by simp
  right_inv j := by
    apply Fin.ext
    exact List.get_idxOf (List.nodup_dedup _) _

end Catalog

structure Oracle (ε : Type) (D : ι → Type) where
  test : Row D → Bool
  ask : Pins D → Except ε (Option (Row D))

def Narrow (S : Set (Row D)) (d : ℕ) : Prop :=
  ∀ i, ∃ A : Finset (D i), A.card ≤ d ∧ ∀ x ∈ S, x i ∈ A

theorem Narrow.subset {S T : Set (Row D)} {d : ℕ} (hs : Narrow S d)
    (ht : T ⊆ S) : Narrow T d := by
  intro i
  obtain ⟨A,ha,h⟩ := hs i
  exact ⟨A,ha,fun x hx => h x (ht hx)⟩

structure Correct (B : ε → Prop) (S : Set (Row D)) (Q : Oracle ε D) : Prop where
  test : Decides S Q.test
  ask : ∀ p, Holds B (Seed (restrictTo S p)) (Q.ask p)

def allOf {n : ℕ} (R : Fin n → Set (Row D)) : Set (Row D) := {x | ∀ i, x ∈ R i}

/-- Solvers receive data only. Width and the hidden operations enter the proof. -/
abbrev Solver :=
  ∀ {ι ε : Type} {D : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)],
    Catalog D → {n : ℕ} → (Fin (n+1) → Oracle ε D) → Oracle ε D

def Solves (d : ℕ) (solver : Solver) : Prop :=
  ∀ {ι ε : Type} {D : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (L : Catalog D) {n : ℕ} (Q : Fin (n+1) → Oracle ε D)
    (B : ε → Prop) (R : Fin (n+1) → Set (Row D)) (m : Malcev D),
    (∀ i, Correct B (R i) (Q i)) → (∀ i, Stable m (R i)) →
    (∀ i, Narrow (R i) d) → Correct B (allOf R) (solver L Q)

def tests {n : ℕ} (Q : Fin n → Oracle ε D) (x : Row D) :=
  (List.finRange n).all (fun i => (Q i).test x)

theorem tests_correct {n : ℕ} {Q : Fin n → Oracle ε D} {R : Fin n → Set (Row D)}
    {B : ε → Prop} (h : ∀ i, Correct B (R i) (Q i)) :
    Decides (allOf R) (tests Q) := by
  intro x
  simp only [tests,List.all_eq_true,List.mem_finRange,forall_true_left]
  exact forall_congr' (fun i => (h i).test x)

def emptyPins (D : ι → Type) : Pins D := fun _ => none

theorem restrict_empty (S : Set (Row D)) : restrictTo S (emptyPins D) = S := by
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ => Or.inl rfl⟩⟩

theorem Correct.ask_empty {Q : Oracle ε D} {S : Set (Row D)} {B : ε → Prop}
    (h : Correct B S Q) : Holds B (Seed S) (Q.ask (emptyPins D)) := by
  have hs := h.ask (emptyPins D)
  rwa [restrict_empty] at hs

def chooseFirst (f : α → Except ε (Option (Row D))) :
    List α → Except ε (Option (Row D))
  | [] => .ok none
  | a :: xs => (f a).bind fun q =>
      match q with
      | none => chooseFirst f xs
      | some y => .ok (some y)

def anyOf (R : α → Set (Row D)) (xs : List α) := {x | ∃ a ∈ xs, x ∈ R a}

theorem chooseFirst_correct {f : α → Except ε (Option (Row D))} {R : α → Set (Row D)}
    {B : ε → Prop} {xs : List α} (h : ∀ i ∈ xs, Holds B (Seed (R i)) (f i)) :
    Holds B (Seed (anyOf R xs)) (chooseFirst f xs) := by
  induction xs with
  | nil => exact ⟨by simp,by simp [anyOf,Set.Nonempty]⟩
  | cons a xs ih =>
    rw [chooseFirst]
    apply (h a List.mem_cons_self).bind
    intro q hq
    cases q with
    | none =>
      apply (ih (fun i hi => h i (List.mem_cons_of_mem _ hi))).mono
      intro p hp
      constructor
      · intro y hy
        obtain ⟨i,hi,he⟩ := hp.sound _ hy
        exact ⟨i,List.mem_cons_of_mem _ hi,he⟩
      · rintro ⟨x,i,hi,hx⟩
        rcases List.mem_cons.mp hi with rfl|hi
        · obtain ⟨_,he⟩ := hq.complete ⟨x,hx⟩
          contradiction
        exact hp.complete ⟨x,i,hi,hx⟩
    | some y =>
      exact ⟨fun x hx => ⟨a,List.mem_cons_self,hq.sound x hx⟩,fun _ => ⟨y,rfl⟩⟩

theorem narrow_one {S : Set (Row D)} (hn : Narrow S 1) {x y : Row D} (hx : x ∈ S)
    (hy : y ∈ S) : x = y := by
  funext i
  obtain ⟨A,ha,hb⟩ := hn i
  exact Finset.card_le_one.mp ha _ (hb _ hx) _ (hb _ hy)

def base : Solver := by
  intro ι ε D _ _ _ _ L n Q
  exact ⟨tests Q,fun p => ((Q 0).ask p).bind fun q => .ok (q.filter (tests Q))⟩

theorem base_correct : Solves 1 base := by
  intro ι ε D _ _ _ _ L n Q B R m h _ hn
  refine ⟨tests_correct h,fun p => ?_⟩
  apply ((h 0).ask p).bind
  intro q hq
  constructor
  · intro x hx
    obtain ⟨he,ht⟩ := Option.filter_eq_some_iff.mp hx
    exact ⟨(tests_correct h x).mp ht,(hq.sound x he).2⟩
  · rintro ⟨x,hx,hp⟩
    obtain ⟨y,hy⟩ := hq.complete ⟨x,hx 0,hp⟩
    have he := narrow_one (hn 0) (hx 0) (hq.sound _ hy).1
    subst y
    exact ⟨x,Option.filter_eq_some_iff.mpr ⟨hy,(tests_correct h x).mpr hx⟩⟩

end Learning

end Holant.ClassicalSum

