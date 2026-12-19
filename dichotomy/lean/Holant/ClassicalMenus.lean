import Holant.ClassicalSlices

/-!
# Computing inactive table domains

Each variable h(j,t) takes its menu from the first sampled constraint with
x_j = t. Unused inputs retain their original values. A table satisfying
all active constraints automatically realizes every requested menu entry.
Widths therefore drop together with those of the active fibers.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε : Type} {D : ι → Type} {B : ε → Prop} {m : Malcev D}
  [DecidableEq ι] [∀ i, DecidableEq (D i)]

abbrev Cell (D : ι → Type) := Sigma (Entry D)

def enumerate (L : Catalog D) (probe : Cell D → Except ε Bool) : Except ε (Menus D) :=
  (batch (fun p => (probe p).bind fun b => .ok (if b then some p else none))
    L.entries.entries.indices).bind fun ys =>
      .ok (fun p => (L.values p.1).filter (fun a => decide (some (⟨p,a⟩ : Cell D) ∈ ys)))

theorem enumerate_correct {probe : Cell D → Except ε Bool} {P : Cell D → Prop}
    (L : Catalog D) (hp : ∀ c, Holds B (fun b => b = true ↔ P c) (probe c)) :
    Holds B (fun M => ∀ p a, a ∈ M p ↔ P ⟨p,a⟩) (enumerate L probe) := by
  let R (p : Cell D) (q : Option (Cell D)) := ∀ c, q = some c ↔ c = p ∧ P p
  have hh (p : Cell D) : Holds B (R p)
      ((probe p).bind fun b => .ok (if b then some p else none)) := by
    apply (hp p).bind
    intro b hb
    change R p _
    intro c
    cases b <;> simp [← hb,eq_comm]
  unfold enumerate
  apply (batch_correct (xs := L.entries.entries.indices) (fun c _ => hh c)).bind
  intro ys hy
  change ∀ p a, a ∈ _ ↔ P ⟨p,a⟩
  intro p a
  rw [List.mem_filter,decide_eq_true_eq,and_iff_right (L.full p.1 a)]
  constructor
  · intro hc
    obtain ⟨u,_,hu⟩ := hy.sound (some ⟨p,a⟩) hc
    obtain ⟨rfl,he⟩ := (hu _).mp rfl
    exact he
  · intro hc
    obtain ⟨u,hu,hv⟩ := hy.complete ⟨p,a⟩ (L.entries.entries.complete _)
    rwa [← (hv _).mpr ⟨rfl,hc⟩]

variable {n : ℕ} (X : Fin n → Row D) (R : Fin n → Set (Row D))
  (Q : Fin n → Oracle ε D)

def source (p : Sigma D) := (List.finRange n).find? (fun i => decide (X i p.1 = p.2))

omit [DecidableEq ι] in
theorem source_hit (i : Fin n) (j : ι) : ∃ s, source X ⟨j,X i j⟩ = some s := by
  unfold source
  cases h : (List.finRange n).find? (fun t => decide (X t j = X i j)) with
  | some s => exact ⟨s,rfl⟩
  | none => exact (List.find?_eq_none.mp h i (List.mem_finRange _) (decide_eq_true rfl)).elim

omit [DecidableEq ι] in
theorem source_value {p : Sigma D} {i : Fin n} (h : source X p = some i) : X i p.1 = p.2 :=
  by
    unfold source at h
    have he := List.find?_some h
    exact of_decide_eq_true he

def listed (p : Sigma D) (a : D p.1) :=
  match source X p with
  | none => a = p.2
  | some i => ∃ y ∈ R i, y p.1 = a

def probeCell (c : Cell D) : Except ε Bool :=
  match source X c.1 with
  | none => .ok (decide (c.2 = c.1.2))
  | some i => ((Q i).ask (onlyAt c.1.1 c.2)).bind fun q => .ok q.isSome

def enough (M : Menus D) := ∀ p a, a ∈ M p ↔ listed X R p a

theorem probe_correct (h : ∀ i, Correct B (R i) (Q i)) (c : Cell D) :
    Holds B (fun b => b = true ↔ listed X R c.1 c.2) (probeCell X Q c) := by
  unfold probeCell listed
  cases he : source X c.1 with
  | none => exact decide_eq_true_iff
  | some i =>
    apply ((h i).ask _).bind
    intro q hq
    constructor
    · intro hs
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hs
      have hh := hq.sound y hy
      exact ⟨y,hh.1,meets_at.mp hh.2⟩
    · rintro ⟨y,hy,he'⟩
      exact Option.isSome_iff_exists.mpr (hq.complete ⟨y,hy,meets_at.mpr he'⟩)

theorem menus_correct (L : Catalog D) (h : ∀ i, Correct B (R i) (Q i)) :
    Holds B (enough X R) (enumerate L (probeCell X Q)) :=
  enumerate_correct (P := fun c => listed X R c.1 c.2) L (probe_correct X R Q h)

variable {X R} {M : Menus D}

omit [DecidableEq ι] in
theorem enough.narrow {d : ℕ} (h : enough X R M) (hn : ∀ i, Narrow (R i) (d+1)) :
    MenuNarrow M (d+1) := by
  intro p
  cases he : source X p with
  | none =>
    refine ⟨{p.2},by simp,?_⟩
    intro a ha
    have he' := (h p a).mp ha
    simpa [listed,he] using he'
  | some i =>
    obtain ⟨A,hA,hh⟩ := hn i p.1
    refine ⟨A,hA,?_⟩
    intro a ha
    have he' := (h p a).mp ha
    rw [listed,he] at he'
    obtain ⟨y,hy,rfl⟩ := he'
    exact hh y hy

omit [DecidableEq ι] in
theorem enough.stable (h : enough X R M) (hs : ∀ i, Stable m (R i)) : MenuStable m M := by
  intro p a ha b hb c hc
  rw [h,listed] at ha hb hc ⊢
  cases he : source X p with
  | none =>
    simp only [he] at ha hb hc ⊢
    rw [show a = p.2 from ha,show b = p.2 from hb,show c = p.2 from hc,m.left]
  | some i =>
    simp only [he] at ha hb hc ⊢
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    obtain ⟨z,hz,rfl⟩ := hc
    exact ⟨_,hs i hx hy hz,rfl⟩

def trim (X : Fin n → Row D) (f : Table D) : Table D :=
  fun p => if (source X p).isSome then f p else p.2

omit [DecidableEq ι] in
theorem trim_active (X : Fin n → Row D) (f : Table D) (i : Fin n) :
    act (trim X f) (X i) = act f (X i) := by
  funext j
  obtain ⟨s,hs⟩ := source_hit X i j
  simp only [act,trim,hs,Option.isSome_some,↓reduceIte]

omit [DecidableEq ι] in
theorem enough.accepts (h : enough X R M) (f : Table D)
    (hf : ∀ i, act f (X i) ∈ R i) :
    trim X f ∈ allOf (fun i => Cylinder M (X i) (R i)) := by
  intro i
  refine ⟨by rw [trim_active]; exact hf i,?_⟩
  intro p _
  apply (h _ _).mpr
  unfold trim listed
  cases he : source X p with
  | none => rfl
  | some j =>
    refine ⟨_,hf j,?_⟩
    change f ⟨p.1,X j p.1⟩ = f p
    rw [source_value X he]

end Learning

end Holant.ClassicalSum

