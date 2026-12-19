import Holant.ClassicalMenus

/-!
# Finding a map for a nontrivial fork

Fix the table on the maximal agreement set and enumerate the unary map
on the changed coordinate. For each trial the sampled constraints have
width smaller by one. A cell not queried by any sample can be filled
arbitrarily, followed by a literal repair of the fixed entries.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε α : Type} {D : ι → Type} [DecidableEq ι] [∀ i, DecidableEq (D i)]
  {B : ε → Prop} {S : Set (Row D)} {Q : Oracle ε D} {m : Malcev D}
  {i : ι} {a b : D i} {p : Pair D} {d n : ℕ}

/-- Enumerate unary tables on one bounded alphabet by successive updates. -/
def allMaps [DecidableEq α] (ys : List α) : List α → List (α → α)
  | [] => [id]
  | x :: xs => (allMaps ys xs).flatMap fun f => ys.map fun y => Function.update f x y

theorem allMaps_full [DecidableEq α] {ys : List α} (h : ∀ y, y ∈ ys)
    (f : α → α) (xs : List α) :
    ∃ g ∈ allMaps ys xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨id,List.mem_singleton_self _,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨Function.update g x (f x),List.mem_flatMap.mpr
      ⟨g,hg,List.mem_map.mpr ⟨_,h _,rfl⟩⟩,?_⟩
    intro y hy
    by_cases hx : y = x
    · subst y
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hx,he _ ((List.mem_cons.mp hy).resolve_left hx)]

theorem allMaps_complete [DecidableEq α] {xs : List α} (h : ∀ x, x ∈ xs)
    (f : α → α) : f ∈ allMaps xs xs := by
  obtain ⟨g,hg,he⟩ := allMaps_full h f xs
  rwa [← show g = f from funext fun x => he x (h x)]

def imageRow (i : ι) (γ : D i → D i) (x : Row D) := Function.update x i (γ (x i))

def prescription (p : Pair D) (i : ι) (γ : D i → D i) (x : Row D) :=
  onSet (insert i p.fixed) (imageRow i γ x)

def localSet (S : Set (Row D)) (p : Pair D) (i : ι) (γ : D i → D i) (x : Row D) :=
  restrictTo S (prescription p i γ x)

omit [∀ i, DecidableEq (D i)] in
theorem local_narrow (h : MaxFork S i a b p) (hs : Stable m S)
    (hn : Narrow S (d+2)) (γ : D i → D i) (x : Row D) :
    Narrow (localSet S p i γ x) (d+1) := by
  classical
  intro j
  by_cases hj : j ∈ insert i p.fixed
  · refine ⟨{imageRow i γ x j},by simp,?_⟩
    intro y hy
    exact Finset.mem_singleton.mpr ((meets_set.mp hy.2) j hj)
  · have hji : j ≠ i := fun he => hj (he.symm ▸ Finset.mem_insert_self ..)
    have hjp : j ∉ p.fixed := fun he => hj (Finset.mem_insert_of_mem he)
    obtain ⟨A,hA,hf⟩ := fiber_width h hs hji hjp hn (imageRow i γ x)
    refine ⟨A,hA,?_⟩
    intro y hy
    apply hf
    exact ⟨y,⟨hy.1,fun k hk => (meets_set.mp hy.2) k (Finset.mem_insert.mpr hk)⟩,rfl⟩

def repair (p : Pair D) (i : ι) (γ : D i → D i) (f : Table D) : Table D :=
  fun t => (Function.update (fun j => if j ∈ p.fixed then id else fun x => f ⟨j,x⟩)
    i γ t.1) t.2

def Plans (S : Set (Row D)) (X : Fin (n+1) → Row D)
    (p : Pair D) (i : ι) (γ : D i → D i) : Set (Table D) :=
  {f | (∀ k, act f (X k) ∈ S) ∧ (∀ j ∈ p.fixed, ∀ c, f ⟨j,c⟩ = c) ∧
    ∀ c, f ⟨i,c⟩ = γ c}

omit [∀ i, DecidableEq (D i)] in
theorem repair_sample {γ : D i → D i} {x : Row D} {f : Table D}
    (h : act f x ∈ localSet S p i γ x) :
    act (repair p i γ f) x = act f x := by
  have he := meets_set.mp h.2
  funext j
  by_cases hj : j = i
  · subst j
    have hx := he i (Finset.mem_insert_self ..)
    simpa only [act,repair,imageRow,Function.update_self] using hx.symm
  · by_cases hp : j ∈ p.fixed
    · have hx := he j (Finset.mem_insert_of_mem hp)
      simpa only [act,repair,imageRow,Function.update_of_ne hj,hp,↓reduceIte,id_eq] using hx.symm
    · simp only [act,repair,Function.update_of_ne hj,hp,↓reduceIte]

omit [∀ i, DecidableEq (D i)] in
theorem repaired {X : Fin (n+1) → Row D} {γ : D i → D i} {f : Table D}
    (hi : i ∉ p.fixed) (h : ∀ k, act f (X k) ∈ localSet S p i γ (X k)) :
    repair p i γ f ∈ Plans S X p i γ := by
  refine ⟨fun k => by rw [repair_sample (h k)]; exact (h k).1,?_,?_⟩
  · intro j hj c
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    simp only [repair,Function.update_of_ne hn,hj,↓reduceIte,id_eq]
  · intro c
    simp only [repair,Function.update_self]

omit [∀ i, DecidableEq (D i)] in
theorem local_plan {X : Fin (n+1) → Row D} {γ : D i → D i} {f : Table D}
    (h : f ∈ Plans S X p i γ) (k : Fin (n+1)) :
    act f (X k) ∈ localSet S p i γ (X k) := by
  refine ⟨h.1 k,meets_set.mpr ?_⟩
  intro j hj
  by_cases he : j = i
  · subst j
    rw [act,h.2.2,imageRow,Function.update_self]
  · have hj' := (Finset.mem_insert.mp hj).resolve_left he
    rw [act,h.2.1 j hj',imageRow,Function.update_of_ne he]

variable [Fintype ι] [∀ i, Fintype (D i)] {lower : Solver}

def trial (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (X : Fin (n+1) → Row D)
    (p : Pair D) (i : ι) (γ : D i → D i) : Except ε (Option (Table D)) :=
  let V := fun t => slice Q (prescription p i γ (X t))
  (enumerate L (probeCell X V)).bind fun M =>
    let O := lower L.entries (fun t => cylinder M (X t) (V t))
    (O.ask (emptyPins _)).bind fun q => .ok (q.map (repair p i γ))

theorem trial_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (hf : MaxFork S i a b p)
    (L : Catalog D) (X : Fin (n+1) → Row D) (γ : D i → D i) :
    Holds B (Seed (Plans S X p i γ)) (trial lower L Q X p i γ) := by
  let V := fun t => slice Q (prescription p i γ (X t))
  let R := fun t => localSet S p i γ (X t)
  have hv (t) : Correct B (R t) (V t) := slice_correct h _
  have hr (t) : Stable m (R t) := stable_restrict hs _
  have hw (t) : Narrow (R t) (d+1) := local_narrow hf hs hn γ (X t)
  unfold trial
  apply (menus_correct X R V L hv).bind
  intro M hm
  have ho := hl L.entries (fun t => cylinder M (X t) (V t)) B
    (fun t => Cylinder M (X t) (R t)) (onEntries m)
    (fun t => cylinder_correct (hv t) M (X t))
    (fun t => cylinder_stable (hr t) (hm.stable hr) (X t))
    (fun t => cylinder_narrow (hw t) (hm.narrow hw) (X t))
  apply ho.ask_empty.bind
  intro q hq
  constructor
  · intro f he
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp he
    exact repaired hf.free (fun k => (hq.sound _ hg k).1)
  · rintro ⟨f,hf'⟩
    obtain ⟨g,hg⟩ := hq.complete ⟨_,hm.accepts f (local_plan hf')⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨g,hg,rfl⟩⟩

def choices (L : Catalog D) (i : ι) (a b : D i) :=
  (allMaps (L.values i) (L.values i)).filter (fun γ => decide (γ a = b))

def learn (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (X : Fin (n+1) → Row D)
    (p : Pair D) (i : ι) (a b : D i) :=
  chooseFirst (trial lower L Q X p i) (choices L i a b)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] in
theorem feasible_plan (L : Catalog D) (h : Fits S i a b p) (hs : Stable m S)
    {X : Fin (n+1) → Row D} (hx : ∀ k, X k ∈ S) :
    (anyOf (Plans S X p i) (choices L i a b)).Nonempty := by
  let f : Table D := fun t => m.op t.1 t.2 (p.u t.1) (p.v t.1)
  let γ : D i → D i := fun c => m.op i c (p.u i) (p.v i)
  have hγ : γ a = b := by unfold γ; rw [h.source,h.target,m.left]
  refine ⟨f,γ,List.mem_filter.mpr ⟨allMaps_complete (L.full i) γ,decide_eq_true hγ⟩,
    fun k => hs (hx k) h.left h.right,?_,fun _ => rfl⟩
  intro j hj c
  change m.op j c (p.u j) (p.v j) = c
  rw [h.agree j hj,m.right]

theorem learn_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (hf : MaxFork S i a b p)
    (L : Catalog D) {X : Fin (n+1) → Row D} (hx : ∀ k, X k ∈ S) :
    Holds B (fun q => ∃ f : Table D, q = some f ∧ (∀ k, act f (X k) ∈ S) ∧
      (∀ j ∈ p.fixed, ∀ c, f ⟨j,c⟩ = c) ∧ f ⟨i,a⟩ = b)
      (learn lower L Q X p i a b) := by
  unfold learn
  apply (chooseFirst_correct (R := Plans S X p i) (xs := choices L i a b)
    (fun γ _ => trial_correct hl h hs hn hf L X γ)).mono
  intro q hq
  obtain ⟨f,he⟩ := hq.complete (feasible_plan L hf.toFits hs hx)
  obtain ⟨γ,hγ,hs',hid,hf'⟩ := hq.sound f he
  have he' : γ a = b := of_decide_eq_true (List.mem_filter.mp hγ).2
  exact ⟨f,he,hs',hid,(hf' a).trans he'⟩

end Learning

end Holant.ClassicalSum

