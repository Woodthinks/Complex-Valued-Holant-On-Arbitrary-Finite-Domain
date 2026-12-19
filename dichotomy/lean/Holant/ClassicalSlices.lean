import Holant.ClassicalForks

/-!
# Smaller constraints for a sampled table

The constraint of a sample x checks the active entries h(j,x_j) against a
pinned copy of the original relation. Each inactive entry is independently
restricted to a short list. One query suffices to answer any pinning of
the resulting constraint.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε α : Type} {D : ι → Type} {B : ε → Prop}
  {Q : Oracle ε D} {S : Set (Row D)} {m : Malcev D}
  [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

/-- Restrict an oracle to a row of prescribed entries. -/
def slice (Q : Oracle ε D) (p : Pins D) : Oracle ε D where
  test x := Q.test x && decide (Meets p x)
  ask q := (Q.ask (combine p q)).bind fun v =>
    .ok (v.filter (fun x => decide (Meets q x)))

omit [∀ i, Fintype (D i)] in
theorem slice_correct (h : Correct B S Q) (p : Pins D) :
    Correct B (restrictTo S p) (slice Q p) := by
  constructor
  · intro x
    simp only [slice,Bool.and_eq_true,h.test x,decide_eq_true_eq,restrictTo,Set.mem_ofPred_eq]
  · intro q
    apply (h.ask (combine p q)).bind
    intro v hv
    constructor
    · intro y hy
      obtain ⟨he,hq⟩ := Option.filter_eq_some_iff.mp hy
      obtain ⟨hs,hp⟩ := hv.sound _ he
      exact ⟨⟨hs,meets_first hp⟩,of_decide_eq_true hq⟩
    · rintro ⟨x,⟨hs,hp⟩,hq⟩
      obtain ⟨y,he⟩ := hv.complete ⟨x,hs,meets_combine hp hq⟩
      have hy := meets_second hp hq (hv.sound _ he).2
      exact ⟨y,Option.filter_eq_some_iff.mpr ⟨he,decide_eq_true hy⟩⟩

abbrev Menus (D : ι → Type) := (p : Sigma D) → List (D p.1)

def Passive (M : Menus D) (x : Row D) (f : Table D) :=
  ∀ p : Sigma D, p.2 ≠ x p.1 → f p ∈ M p

instance passiveDecidable (M : Menus D) (x : Row D) (f : Table D) :
    Decidable (Passive M x f) := by
  unfold Passive
  infer_instance

def Cylinder (M : Menus D) (x : Row D) (S : Set (Row D)) : Set (Table D) :=
  {f | act f x ∈ S ∧ Passive M x f}

def rangeOf (M : Menus D) (x : Row D) (q : Pins (Entry D)) (y : Row D) : Table D :=
  fun p =>
    if p.2 = x p.1 then y p.1
    else ((M p).find? fun t => decide (q p = none ∨ q p = some t)).getD p.2

def request (x : Row D) (q : Pins (Entry D)) : Pins D := fun i => q ⟨i,x i⟩

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem range_act (M : Menus D) (x : Row D) (q : Pins (Entry D)) (y : Row D) :
    act (rangeOf M x q y) x = y := by
  funext i
  simp only [act,rangeOf,↓reduceIte]

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem range_meets {M : Menus D} {x y : Row D} {q : Pins (Entry D)}
    {g : Table D} (hg : Passive M x g) (hq : Meets q g) (hy : Meets (request x q) y) :
    Passive M x (rangeOf M x q y) ∧ Meets q (rangeOf M x q y) := by
  have hh (p : Sigma D) (hp : p.2 ≠ x p.1) :
      rangeOf M x q y p ∈ M p ∧ (q p = none ∨ q p = some (rangeOf M x q y p)) := by
    unfold rangeOf
    rw [ite_eq_right hp]
    cases he : (M p).find? (fun t => decide (q p = none ∨ q p = some t)) with
    | some v =>
      have hf := List.find?_some he
      exact ⟨List.mem_of_find?_eq_some he,of_decide_eq_true hf⟩
    | none => exact (List.find?_eq_none.mp he _ (hg _ hp) (decide_eq_true (hq p))).elim
  refine ⟨fun p hp => (hh p hp).1,?_⟩
  rintro ⟨i,a⟩
  by_cases ha : a = x i
  · subst a
    simpa only [request,rangeOf,↓reduceIte] using hy i
  · exact (hh ⟨i,a⟩ ha).2

def cylinder (M : Menus D) (x : Row D) (Q : Oracle ε D) : Oracle ε (Entry D) where
  test f := Q.test (act f x) && decide (Passive M x f)
  ask q := (Q.ask (request x q)).bind fun v =>
    .ok ((v.map (rangeOf M x q)).filter (fun f => decide (Passive M x f ∧ Meets q f)))

theorem cylinder_correct (h : Correct B S Q) (M : Menus D) (x : Row D) :
    Correct B (Cylinder M x S) (cylinder M x Q) := by
  constructor
  · intro f
    simp only [cylinder,Bool.and_eq_true,h.test _,decide_eq_true_eq,Cylinder,Set.mem_ofPred_eq]
  · intro q
    apply (h.ask (request x q)).bind
    intro v hv
    constructor
    · intro f hf
      obtain ⟨he,hg⟩ := Option.filter_eq_some_iff.mp hf
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hp,hq⟩ := of_decide_eq_true hg
      exact ⟨⟨by rw [range_act]; exact (hv.sound _ hy).1,hp⟩,hq⟩
    · rintro ⟨g,⟨hs,hg⟩,hq⟩
      obtain ⟨y,hy⟩ := hv.complete ⟨act g x,hs,fun i => hq ⟨i,x i⟩⟩
      have hr := range_meets hg hq (hv.sound _ hy).2
      exact ⟨_,Option.filter_eq_some_iff.mpr
        ⟨Option.map_eq_some_iff.mpr ⟨y,hy,rfl⟩,decide_eq_true hr⟩⟩

def MenuStable (m : Malcev D) (M : Menus D) :=
  ∀ p, ∀ a ∈ M p, ∀ b ∈ M p, ∀ c ∈ M p, m.op p.1 a b c ∈ M p

def MenuNarrow (M : Menus D) (d : ℕ) :=
  ∀ p, ∃ A : Finset (D p.1), A.card ≤ d ∧ ∀ a ∈ M p, a ∈ A

omit [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem cylinder_stable {M : Menus D} (hs : Stable m S) (hm : MenuStable m M)
    (x : Row D) : Stable (onEntries m) (Cylinder M x S) := by
  rintro f g h ⟨hf,hf'⟩ ⟨hg,hg'⟩ ⟨hh,hh'⟩
  exact ⟨hs hf hg hh,fun p hp => hm p _ (hf' p hp) _ (hg' p hp) _ (hh' p hp)⟩

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem cylinder_narrow {M : Menus D} {d : ℕ} (hn : Narrow S d) (hm : MenuNarrow M d)
    (x : Row D) : Narrow (Cylinder M x S) d := by
  rintro ⟨i,a⟩
  by_cases h : a = x i
  · subst a
    obtain ⟨A,hA,he⟩ := hn i
    exact ⟨A,hA,fun f hf => he (act f x) hf.1⟩
  · obtain ⟨A,hA,he⟩ := hm ⟨i,a⟩
    exact ⟨A,hA,fun f hf => he _ (hf.2 ⟨i,a⟩ h)⟩

end Learning

end Holant.ClassicalSum

