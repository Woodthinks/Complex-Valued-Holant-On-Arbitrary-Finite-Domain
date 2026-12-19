import Holant.ClassicalWitness

/-!
# Certifying learned transitions by precomposition

A sample creates a new constraint per sampled row, with one variable per
unary table entry. The implicit conjunction solver gives a pinning oracle
for this relation. Use it to propose all fork moves and to construct a
compact witness of the same table relation. Checking the corresponding
triples certifies all maps or returns a row that strictly lowers the
table potential.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι : Type} {D : ι → Type} {S : Set (Row D)} {m : Malcev D}
  {q : Search D} (L : Catalog D) {s : Row D} {X : List (Row D)}

def full (L : Catalog D) : Menus D := fun p => L.values p.1

theorem full_stable (m : Malcev D) : MenuStable m (full L) :=
  fun _ _ _ _ _ _ _ => L.full _ _

theorem sample_iff (s : Row D) (X : List (Row D)) (x : Row D) :
    x ∈ items (s :: X) ↔ ∃ k, sample X s k = x := by
  constructor
  · intro hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨0,rfl⟩
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨k.succ,rfl⟩
  · rintro ⟨k,rfl⟩
    exact sample_mem (S := items (s :: X)) List.mem_cons_self
      (fun _ h => List.mem_cons_of_mem _ h) _

theorem sampled_iff (S : Set (Row D)) (s : Row D) (X : List (Row D)) :
    allOf (fun k => Cylinder (full L) (sample X s k) S) = admissible (items (s :: X)) S := by
  ext f
  constructor
  · intro h x hx
    obtain ⟨k,rfl⟩ := (sample_iff s X x).mp hx
    exact (h k).1
  · intro h k
    exact ⟨h _ ((sample_iff ..).mpr ⟨k,rfl⟩),fun _ _ => L.full _ _⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (D i)] in
theorem ambient {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d) (S : Set (Row D)) :
    Narrow S d := by
  intro i
  exact ⟨Finset.univ,by simpa using hd i,fun _ _ => Finset.mem_univ _⟩

def sampleQuery (d : ℕ) (q : Search D) (s : Row D) (X : List (Row D)) : Search (Entry D) :=
  extract (solve d L.entries (fun k => cylinder (full L) (sample X s k) (asOracle q)))

variable {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d+1)

include hd in
theorem sampleQuery_correct (h : Searches S q) (hs : Stable m S) (s : Row D) (X : List (Row D)) :
    Searches (admissible (items (s :: X)) S) (sampleQuery L d q s X) := by
  rw [← sampled_iff L]
  apply extract_correct
  apply solve_correct d L.entries _ _ _ (onEntries m)
  · exact fun k => cylinder_correct (asOracle_correct h) _ _
  · exact fun k => cylinder_stable hs (full_stable L m) _
  · exact fun k => ambient (D := Entry D) (fun p => hd p.1) _

def checks (G W : List (Table D)) (Y : List (Row D)) :=
  G.flatMap fun g => W.flatMap fun f => Y.map (fun x => (f,act g x))

def failure (test : Row D → Bool) (G W : List (Table D)) (Y : List (Row D)) :=
  ((checks G W Y).find? (fun z => !(test (act z.1 z.2)))).map Prod.snd

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem failure_iff {test : Row D → Bool} (h : Decides S test)
    (G W : List (Table D)) (Y : List (Row D)) :
    failure test G W Y = none ↔
      ∀ g ∈ items G, ∀ f ∈ items W, ∀ u ∈ items Y, act f (act g u) ∈ S := by
  constructor
  · intro he g hg f hf x hx
    rw [failure,Option.map_eq_none_iff] at he
    have hm : (f,act g x) ∈ checks G W Y := List.mem_flatMap.mpr
      ⟨g,hg,List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨x,hx,rfl⟩⟩⟩
    apply (h _).mp
    by_contra hh
    exact List.find?_eq_none.mp he _ hm (by simp [hh])
  · intro ht
    rw [failure,Option.map_eq_none_iff,List.find?_eq_none]
    rintro z hz
    obtain ⟨g,hg,hf'⟩ := List.mem_flatMap.mp hz
    obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hf'
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hx'
    simp [(h _).mpr (ht _ hg _ hf _ hx)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem failure_sound {test : Row D → Bool} (h : Decides S test)
    {G W : List (Table D)} {Y : List (Row D)} {y : Row D}
    (hg : items G ⊆ admissible (items Y) S) (hw : items W ⊆ admissible (items Y) S)
    (he : failure test G W Y = some y) : Failed S Y y := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp he
  have hh := List.find?_some hz
  obtain ⟨g,hg',hf'⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hz)
  obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hf'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hx'
  refine ⟨hg hg' x hx,f,hw hf,?_⟩
  intro h'
  simp [(h _).mpr h'] at hh

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem checks_count (G W : List (Table D)) (Y : List (Row D)) :
    (checks G W Y).length = G.length * (W.length * Y.length) := by
  simp [checks,List.length_flatMap]

def assess (d : ℕ) (q : Search D) (s : Row D) (X : List (Row D)) :
    Except (Row D) (List (Table D)) :=
  let E := sampleQuery L d q s X
  let G := proposals L E
  let W := witness L.entries E
  match failure (memberTest q) G W (s :: X) with
  | none => .ok G
  | some y => .error y

include hd in
theorem assess_correct (h : Searches S q) (hs : Stable m S) (hs' : s ∈ S)
    (hx : items X ⊆ S) :
    Holds (Failed S (s :: X)) (fun G =>
      Represents L.order ⟨some s,G⟩ S ∧ G.length ≤ L.keys.length) (assess L d q s X) := by
  let Y := s :: X
  let E := sampleQuery L d q s X
  let G := proposals L E
  let W := witness L.entries E
  have hy : items Y ⊆ S := by
    intro x h'
    rcases List.mem_cons.mp h' with rfl|hm
    · exact hs'
    exact hx hm
  have he := sampleQuery_correct L hd h hs s X
  obtain ⟨hg,hc⟩ := proposals_correct L hy hs he
  have hw := witness_correct L.entries he (stable_admissible hs _)
  have htest := memberTest_correct h
  dsimp only [assess]
  cases hf : failure (memberTest q) (proposals L (sampleQuery L d q s X))
      (witness L.entries (sampleQuery L d q s X)) (s :: X) with
  | none =>
    have ht := certify hs hy ⟨s,List.mem_cons_self⟩ hc hg hw
      ((failure_iff htest G W Y).mp hf)
    exact ⟨⟨fun x hx' => Option.some.inj hx' ▸ hs',fun _ => ⟨s,rfl⟩,
      fun _ hm => ht hm,hc⟩,List.length_filterMap_le _ _⟩
  | some y => exact failure_sound htest hg hw.sub hf

theorem assess_count (s : Row D) (X : List (Row D)) :
    let E := sampleQuery L d q s X
    (checks (proposals L E) (witness L.entries E) (s :: X)).length ≤
      L.keys.length * ((1 + L.entries.keys.length * 2) * (X.length + 1)) := by
  dsimp only
  rw [checks_count,List.length_cons]
  exact Nat.mul_le_mul (List.length_filterMap_le _ _) (Nat.mul_le_mul_right _ (witness_size _ _))

end Learning

end Holant.ClassicalSum

