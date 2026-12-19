import Holant.ClassicalCompiler
import Holant.ClassicalElimination

/-!
# Compiling a weighted elimination step

The eliminated position remains as a free dummy coordinate. This keeps
the sort data fixed throughout the computation. The table of directions
and the new support are materialized as transition certificates. No
query to an earlier pinning routine survives the compilation step.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open Learning (Catalog)

variable {ι K : Type} {D : ι → Type} [DecidableEq ι]

def rows (i : ι) (f : Row D → K) (x : Row D) (z : D i) : K :=
  f (Function.update x i z)

def projected (i : ι) (Q : Search D) : Search D :=
  fun p => (Q (Function.update p i none)).map fun x =>
    Function.update x i ((p i).getD (x i))

def nz [Zero K] (f : Row D → K) := {x | f x ≠ 0}

section Output

variable [Field K] {i : ι} {f : Row D → K} {Q : Search D}

theorem projected_correct (i : ι) (h : Searches (nz f) Q) :
    Searches (active (rows i f)) (projected i Q) := by
  constructor
  · intro p y hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨hs,hp⟩ := h.sound _ _ hx
    refine ⟨⟨x i,?_⟩,?_⟩
    · simpa [rows] using (show f x ≠ 0 from hs)
    · intro j
      by_cases e : j = i
      · subst j
        cases p i <;> simp
      simpa [e] using hp j
  · rintro p x ⟨⟨z,hz⟩,hp⟩
    have hh : Meets (Function.update p i none) (Function.update x i z) := by
      intro j
      by_cases e : j = i
      · subst j; simp
      simpa [e] using hp j
    obtain ⟨y,hy⟩ := h.complete _ _ ⟨hz,hh⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨y,hy,rfl⟩⟩

end Output

structure Cache (D : ι → Type) (K : Type) where
  entry : Program (Row D) (Row D) K
  support : Certificate D

namespace Cache

variable [Field K] [DecidableEq K] [Fintype ι] [∀ j, Fintype (D j)]
  [∀ j, DecidableEq (D j)] (L : Catalog D) (d : ℕ)

/-- Local test data for a single direction. -/
abbrev Item (D : ι → Type) (Z K : Type) := Certificate D × Option (Z × K)

def items (i : ι) (Q : Search D) (F : Row D → D i → K) : List (Item D (D i) K) :=
  (sweep L.order L.values Q (colorOf (L.values i) F)).map fun r =>
    (Learning.compile L d (classQuery L.order L.values (L.values i) Q F r),
      advice (L.values i) (F r))

def tests {Z : Type} (data : List (Item D Z K)) : List (Record (Row D) Z K) :=
  data.map fun a => (membership (Learning.offline L a.1),a.2)

def advance (c : Cache D K) (f : Row D → K) (i : ι) : Cache D K :=
  let Q := projected i (Learning.offline L c.support)
  let F := rows i (c.entry.run f)
  let data := items L d i Q F
  let probe := compile (tests L data) (fun x z => Function.update x i z)
  ⟨probe.thenRun c.entry,
    Learning.compile L d (unionQuery L.order L.values (L.values i) Q F)⟩

def start (K : Type) [One K] (Q : Search D) : Cache D K :=
  ⟨Program.identity _ K, Learning.compile L d Q⟩

structure Valid (f g : Row D → K) (c : Cache D K) : Prop where
  entry : c.entry.run f = g
  search : Searches (nz g) (Learning.offline L c.support)
  small : c.support.maps.length ≤ L.keys.length

variable {i : ι} {Q : Search D} {F : Row D → D i → K}
  {c : Cache D K} {f g : Row D → K} {m m' : Malcev D} {d : ℕ}

variable (hd : ∀ j, Fintype.card (D j) ≤ d+1)

include hd in
omit [DecidableEq K] in
theorem start_valid (hq : Searches (nz f) Q) (hs : Stable m (nz f)) :
    Valid L f f (start L d K Q) :=
  ⟨Program.run_identity _,Learning.offline_correct L hd hq hs,
    (Learning.compile_correct L hd hq hs).2⟩

include hd in
theorem items_correct (hq : Searches (active F) Q)
    (hc : Congruence m (active F) (colorOf (L.values i) F)) :
    ClassTests (L.values i) F (sweep L.order L.values Q (colorOf (L.values i) F))
      (fun r => membership (Learning.offline L (Learning.compile L d
        (classQuery L.order L.values (L.values i) Q F r)))) := by
  intro r _ x
  exact membership_correct (Learning.offline_correct L hd
    (classQuery_correct L.order L.values _ hq L.full hc r) (hc.fiber _)) x

include hd in
theorem items_size {b : ℕ} (hq : Searches (active F) Q)
    (hc : Congruence m (active F) (colorOf (L.values i) F))
    (hb : FewColors (active F) (colorOf (L.values i) F) b) :
    (items L d i Q F).length ≤ b ∧
      ∀ a ∈ items L d i Q F, a.1.maps.length ≤ L.keys.length := by
  unfold items
  rw [List.length_map]
  refine ⟨level_length L.order L.values _ hq hb _,?_⟩
  intro a ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  exact (Learning.compile_correct L hd
    (classQuery_correct L.order L.values _ hq L.full hc r) (hc.fiber _)).2

include hd in
theorem advance_valid (hv : Valid L f g c)
    (hc : Congruence m (active (rows i g)) (colorOf (L.values i) (rows i g)))
    (hs : Stable m' (nz (partialSum (rows i g)))) :
    Valid L f (partialSum (rows i g)) (advance L d c f i) := by
  have hq := projected_correct i hv.search
  have hu := unionQuery_correct L.order L.values _ hq L.full (L.full i) hc
  unfold advance
  rw [hv.entry]
  refine ⟨?_,Learning.offline_correct L hd hu hs,(Learning.compile_correct L hd hu hs).2⟩
  dsimp only
  rw [Program.run_thenRun,hv.entry]
  simp only [tests,items,List.map_map,Function.comp_def]
  exact step_correct L.order L.values (L.values i)
    (fun x z => Function.update x i z) g (fun _ _ => rfl) hq L.full
    (L.full i) hc _ (items_correct L hd hq hc)

end Cache

end Holant.ClassicalSum

