import Holant.ClassicalSolver

/-!
# Compact witnesses and entry prescriptions

A completion oracle yields both rows of a witness at each fork. For a
sampled table relation, a second use of the oracle pins exactly the
prefix identity and the required fork value.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι α : Type} {D : ι → Type} {S : Set (Row D)} {m : Malcev D}
  {q : Search D} {i : ι} {a b : D i}

def unbox : Except Empty α → α
  | .ok x => x
  | .error e => Empty.elim e

theorem unbox_ok {P : α → Prop} {r : Except Empty α}
    (h : Holds (fun _ => False) P r) : P (unbox r) := by
  cases r with
  | ok _ => exact h
  | error e => exact Empty.elim e

def memberTest (q : Search D) (x : Row D) :=
  (q (fun i => some (x i))).isSome

theorem memberTest_correct (h : Searches S q) : Decides S (memberTest q) := by
  intro x
  rw [memberTest,Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hs,hp⟩ := h.sound _ _ hy
    have he : x = y := by
      funext i
      exact Option.some.inj ((hp i).resolve_left (Option.some_ne_none _))
    exact he.symm ▸ hs
  · intro hx
    exact h.complete _ x ⟨hx,fun _ => Or.inr rfl⟩

def asOracle (q : Search D) : Oracle Empty D := raw (memberTest q) q

theorem asOracle_correct (h : Searches S q) :
    Correct (fun _ : Empty => False) S (asOracle q) :=
  raw_correct (memberTest_correct h) h

variable [Fintype ι] [DecidableEq ι] (L : Catalog D)

def findFork (q : Search D) (k : Key D) : Option (Pair D) :=
  unbox (agreePair (asOracle q) (before L.order k.1) k.1 k.2.1 k.2.2)

theorem findFork_correct (h : Searches S q) (hs : Stable m S) (i : ι) (a b : D i) :
    TestedPair S (before L.order i) i a b (findFork L q ⟨i,a,b⟩) := by
  exact unbox_ok (agreePair_correct (asOracle_correct h) hs
    (fun hi => Nat.lt_irrefl _ ((before_iff L.order i i).mp hi)) a b)

def rowsOf (p : Option (Pair D)) : List (Row D) :=
  match p with
  | none => []
  | some t => [t.u,t.v]

def witness (q : Search D) : List (Row D) :=
  (q (emptyPins _)).toList ++ L.keys.flatMap (fun k => rowsOf (findFork L q k))

def items (xs : List α) : Set α := {x | x ∈ xs}

theorem witness_correct (h : Searches S q) (hs : Stable m S) :
    Compact L.order (items (witness L q)) S := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (h.sound _ _ (Option.mem_toList.mp hx)).1
    obtain ⟨⟨i,a,b⟩,_,he⟩ := List.mem_flatMap.mp hx
    cases hp : findFork L q ⟨i,a,b⟩ with
    | none => rw [hp] at he; contradiction
    | some p =>
      have hf := ((findFork_correct L h hs i a b).valid _ hp).2
      rw [hp] at he
      simp only [rowsOf,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact hf.left
      · exact hf.right
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := h.complete (emptyPins _) x ⟨hx,fun _ => Or.inl rfl⟩
    exact ⟨y,List.mem_append.mpr (Or.inl (Option.mem_toList.mpr hy))⟩
  · rintro i a b ⟨x,hx,y,hy,hp,ha,hb⟩
    have hh := findFork_correct L h hs i a b
    obtain ⟨p,he⟩ := hh.complete ⟨x,hx,y,hy,
      fun j hj => hp j ((before_iff L.order i j).mp hj),ha,hb⟩
    obtain ⟨hf,hv⟩ := hh.valid p he
    have hm (z : Row D) (hz : z ∈ [p.u,p.v]) : z ∈ items (witness L q) :=
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨⟨i,a,b⟩,L.keys_complete _,by rw [he]; exact hz⟩))
    refine ⟨_,hm _ List.mem_cons_self,_,hm _ (List.mem_cons_of_mem _ List.mem_cons_self),
      ?_,hv.source,hv.target⟩
    intro j hj
    apply hv.agree j
    rw [hf]
    exact (before_iff L.order i j).mpr hj

theorem witness_size (q : Search D) : (witness L q).length ≤ 1 + L.keys.length * 2 := by
  have hp (qs : List (Key D)) :
      (qs.flatMap (fun k => rowsOf (findFork L q k))).length ≤ qs.length * 2 := by
    induction qs with
    | nil => simp
    | cons k xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      cases he : findFork L q k <;> simp only [rowsOf,List.length_cons,List.length_nil] at ih ⊢ <;> omega
  rw [witness,List.length_append]
  exact Nat.add_le_add (by cases q (emptyPins _) <;> simp) (hp _)

variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def movePins (o : OrderOf ι) (k : Key D) : Pins (Entry D) :=
  prescribe (D := Entry D)
    (Finset.univ.filter (fun p => (o p.1).val < (o k.1).val))
    (identity D) ⟨k.1,k.2.1⟩ k.2.2

theorem movePins_iff (o : OrderOf ι) (k : Key D) (f : Table D) :
    Meets (movePins o k) f ↔ Moves o f k.1 k.2.1 k.2.2 := by
  unfold movePins
  rw [meets_prescribe (by simp)]
  constructor
  · exact fun h => ⟨fun j hj c => h.1 ⟨j,c⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hj⟩),h.2⟩
  · exact fun h => ⟨fun p hp => h.1 _ (Finset.mem_filter.mp hp).2 _,h.2⟩

def proposals (q : Search (Entry D)) : List (Table D) :=
  L.keys.filterMap (fun k => q (movePins L.order k))

theorem proposals_correct {X : Set (Row D)} {q : Search (Entry D)}
    (hx : X ⊆ S) (hs : Stable m S) (h : Searches (admissible X S) q) :
    items (proposals L q) ⊆ admissible X S ∧ Covers L.order S (items (proposals L q)) := by
  constructor
  · intro f hf
    obtain ⟨k,_,he⟩ := List.mem_filterMap.mp hf
    exact (h.sound _ _ he).1
  · intro i a b hF
    obtain ⟨f,hf,hm⟩ := fork_transition hs hF
    let k : Key D := ⟨i,a,b⟩
    obtain ⟨g,hg⟩ := h.complete (movePins L.order k) f
      ⟨fun x h' => hf _ (hx h'),(movePins_iff ..).mpr hm⟩
    exact ⟨g,List.mem_filterMap.mpr ⟨k,L.keys_complete _,hg⟩,
      (movePins_iff ..).mp (h.sound _ _ hg).2⟩

end Learning

end Holant.ClassicalSum

