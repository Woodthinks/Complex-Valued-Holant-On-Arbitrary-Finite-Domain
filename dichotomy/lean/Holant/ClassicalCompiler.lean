import Holant.ClassicalAudit

/-!
# Compiling pinning oracles to transitions

The program authenticates unary tables by precomposition on a small
witness, retaining failed rows. Its output answers pinning queries without
any calls to the input oracle. A width parameter equal to one less than
the largest allowed sort size suffices.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι : Type} {D : ι → Type} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {S : Set (Row D)} {m : Malcev D} {q : Search D}
  (L : Catalog D) {s : Row D} {X : List (Row D)} {d k : ℕ}

def rounds (L : Catalog D) (d : ℕ) (q : Search D) (s : Row D) :
    ℕ → List (Row D) → List (Table D)
  | 0, _ => []
  | k+1, X =>
    match assess L d q s X with
    | .ok fs => fs
    | .error y => rounds L d q s k (y :: X)

noncomputable def remaining (S : Set (Row D)) (s : Row D) (X : List (Row D)) :=
  potential L.entries.order (admissible (items (s :: X)) S)

theorem smaller {x : Row D} (hs : Stable m S) (h : Failed S (s :: X) x) :
    remaining L S s (x :: X) < remaining L S s X := by
  obtain ⟨_,f,hf,hx⟩ := h
  apply potential_drop _ (stable_admissible hs _) (stable_admissible hs _)
  have hu : items (s :: X) ⊆ items (s :: x :: X) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|he
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  exact refine_sample hu hf (List.mem_cons_of_mem _ List.mem_cons_self) hx

def fuel (D : ι → Type) [∀ i, Fintype (D i)] (d : ℕ) :=
  Fintype.card (Sigma D) * ((d+1)*(d+1)) + 2

variable (hd : ∀ i, Fintype.card (D i) ≤ d+1)

include hd in
omit [DecidableEq ι] [∀ i, DecidableEq (D i)] in
theorem fuel_bound : fuel D d ≤ Fintype.card ι * (d+1) * ((d+1)*(d+1)) + 2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (entry_count hd)) _

include hd in
theorem rounds_correct (h : Searches S q) (hs : Stable m S) (hs' : s ∈ S)
    (hx : items X ⊆ S) (hk : remaining L S s X < k) :
    Represents L.order ⟨some s,rounds L d q s k X⟩ S ∧
      (rounds L d q s k X).length ≤ L.keys.length := by
  induction k generalizing X with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    have hh := assess_correct L hd h hs hs' hx
    rw [rounds]
    cases he : assess L d q s X with
    | ok fs => rw [he] at hh; exact hh
    | error y =>
      rw [he] at hh
      have hf : Failed S (s :: X) y := hh
      apply ih _ ((smaller L hs hf).trans_le (Nat.le_of_lt_succ hk))
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz'
      · exact hf.1
      exact hx hz'

def compile (L : Catalog D) (d : ℕ) (q : Search D) : Certificate D :=
  match q (emptyPins _) with
  | none => ⟨none,[]⟩
  | some s => ⟨some s,rounds L d q s (fuel D d) []⟩

include hd in
theorem compile_correct (h : Searches S q) (hs : Stable m S) :
    Represents L.order (compile L d q) S ∧
      (compile L d q).maps.length ≤ L.keys.length := by
  unfold compile
  cases he : q (emptyPins D) with
  | none =>
    have hz (x : Row D) (hx : x ∈ S) : False := by
      obtain ⟨_,hf⟩ := h.complete (emptyPins D) x ⟨hx,fun _ => Or.inl rfl⟩
      simp [he] at hf
    refine ⟨⟨by simp,fun ⟨x,hx⟩ => (hz x hx).elim,by simp,?_⟩,Nat.zero_le _⟩
    rintro _ _ _ ⟨x,hx,_⟩
    exact (hz x hx).elim
  | some s =>
    have hle := potential_bound L.entries.order (admissible (items [s]) S)
      (D := Entry D) (fun p => hd p.1)
    exact rounds_correct L hd h hs (h.sound _ _ he).1 (X := [])
      (fun _ h' => False.elim (List.not_mem_nil h')) (Nat.lt_succ_of_le hle)

/-- This program receives only the compiled certificate and the catalog. -/
def offline (L : Catalog D) (c : Certificate D) : Search D :=
  search L.order c L.keys L.indices

include hd in
theorem offline_correct (h : Searches S q) (hs : Stable m S) :
    Searches S (offline L (compile L d q)) :=
  search_correct L.order _ _ L.indices L.complete L.keys_complete (compile_correct L hd h hs).1 hs

variable {n : ℕ}

def compiledIntersection (L : Catalog D) (d : ℕ) (test : Fin (n+1) → Row D → Bool)
    (qs : Fin (n+1) → Search D) :=
  compile L d (conjunction d L test qs)

include hd in
/-- The input operations on the underlying sorts are existential data in
the proof and do not occur in the program. -/
theorem intersection_correct
    {test : Fin (n+1) → Row D → Bool} {qs : Fin (n+1) → Search D}
    {R : Fin (n+1) → Set (Row D)}
    (ht : ∀ i, Decides (R i) (test i)) (hq : ∀ i, Searches (R i) (qs i))
    (hs : ∀ i, Stable m (R i)) :
    let c := compiledIntersection L d test qs
    Represents L.order c (allOf R) ∧ c.maps.length ≤ L.keys.length ∧
      Searches (allOf R) (offline L c) := by
  have hh := conjunction_correct d L ht hq hs (fun _ => ambient hd _)
  have hst : Stable m (allOf R) := fun _ _ _ hx hy hz i => hs i (hx i) (hy i) (hz i)
  have hc := compile_correct L hd hh hst
  exact ⟨hc.1,hc.2,offline_correct L hd hh hst⟩

end Learning

end Holant.ClassicalSum

