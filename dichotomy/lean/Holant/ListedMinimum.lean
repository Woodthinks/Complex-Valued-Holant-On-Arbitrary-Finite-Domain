import Holant.ListedRational
import Holant.ListFirst

/-! Deterministic tie breaking for a rational minimization over a listed family. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open scoped Classical

variable {A : Type} (a : Book A) (p : A → Prop) (f : A → ℚ)

def MinimalAt (i : A) := p i ∧ ∀ j, p j → f i ≤ f j

include a in
theorem minimal_exists (h : ∃ i, p i) : ∃ i, MinimalAt p f i := by
  let t := a.entries.toFinset.filter p
  obtain ⟨i,hi⟩ := h
  have he : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (a.complete _),hi⟩⟩
  obtain ⟨j,hj,hg⟩ := t.exists_min_image f he
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun k hk => hg k
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (a.complete _),hk⟩)⟩

def minimize (h : ∃ i, p i) := a.firstOf (MinimalAt p f) (a.minimal_exists p f h)

theorem minimize_spec (h : ∃ i, p i) : MinimalAt p f (a.minimize p f h) :=
  a.first_valid _ _

variable {X : Type} {enc : X → Word} {U : X → Type} {d : ∀ x, Book (U x)}
  {b : ∀ x, U x → Prop} {g : ∀ x, U x → ℚ}

theorem minimum (h : Listable enc d) (he : ∀ x, ∃ i, b x i)
    (hg : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => d (r y)) i →
      Tests code (fun y => b (r y) (i y)) ∧ RatBits code (fun y => g (r y) (i y))) :
    Read enc d (fun x => (d x).minimize (b x) (g x) (he x)) := by
  unfold minimize
  apply Book.select h
  intro Y c r i hr hi
  have w := hg r i hr hi
  unfold MinimalAt
  apply w.1.and
  apply Book.all (h.read r hr)
  intro Z z s j hs hj
  have v := hg (r ∘ s) j (hr.read s hs) hj
  exact v.1.imp ((w.2.read s hs).le v.2)

end Holant.Oracle.Book
