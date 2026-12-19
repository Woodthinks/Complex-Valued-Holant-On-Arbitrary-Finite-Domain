import Holant.ListedOptimal
import Holant.ListPermutation
import Holant.ChannelFlagLoss

/-! Exact block averages, admissibility and the rational loss of a chart. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {n : X → ℕ}
  {f g : ∀ x, Fin (n x) → ℚ}

structure RTable (enc : X → Word) (n : X → ℕ) (f : ∀ x, Fin (n x) → ℚ) : Prop where
  size : Counts enc n
  entry : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
    Computes code (fun y => enc (r y)) → Read code (fun y => fin (n (r y))) i →
    RatBits code (fun y => f (r y) (i y))

namespace RTable
variable (h : RTable enc n f)
include h

theorem read (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    RTable code (fun y => n (r y)) (fun y => f (r y)) :=
  ⟨h.size.read r hr,fun s i hs => h.entry (r ∘ s) i (hr.read s hs)⟩

theorem eligible : Tests enc (fun x => Patch.Eligible (f x)) := by
  have l := list_fin h.size
  unfold Patch.Eligible
  apply Known.and
  · apply Book.all l
    intro Y c r i hr hi
    have z := h.entry r i hr hi
    exact ((RatBits.const _ (-1)).le z).and (z.le (.const _ 1))
  · change Tests enc (fun x => ∀ i j, i ≤ j → f x i ≤ f x j)
    apply Book.all l
    intro Y c r i hr hi
    have z := h.entry r i hr hi
    apply Book.all (l.read r hr)
    intro Z d s j hs hj
    have a : Counts d (fun y => (i (s y)).val) := hi.read s hs
    have b : Counts d (fun y => (j y).val) := hj
    exact (a.le b).imp ((z.read s hs).le (h.entry (r ∘ s) j (hr.read s hs) hj))

theorem cost (k : RTable enc n g) : RatBits enc (fun x => Patch.bill (g x) (f x)) := by
  unfold Patch.bill
  apply Book.ratSum (list_fin h.size)
  intro Y c r i hr hi
  have z := h.entry r i hr hi
  exact (z.mul z).sub ((RatBits.const _ 2).mul (z.mul (k.entry r i hr hi)))

theorem average {t : ∀ x, Fin (n x) → Finset (Fin (n x))}
    (ht : Read enc (fun x => (fin (n x)).menus) t) :
    RTable enc n (fun x i => (∑ k ∈ t x i, f x k) / ↑(t x i).card) := by
  refine ⟨h.size,?_⟩
  intro Y c r i hr hi
  have l := list_fin (h.size.read r hr)
  have z := Book.lookup l (b := fun y _ => (fin (n (r y))).sets) (ht.read r hr) hi
  have a : RatBits c (fun y => ∑ k, if k ∈ t (r y) (i y) then f (r y) k else 0) := by
    apply Book.ratSum l
    intro Z d s j hs hj
    have hmem := Book.member (l.read s hs) (z.read s hs) hj
    exact RatBits.choose hmem (h.entry (r ∘ s) j (hr.read s hs) hj) (.const _ 0)
  have b : RatBits c (fun y => ∑ k, if k ∈ t (r y) (i y) then (1 : ℚ) else 0) := by
    apply Book.ratSum l
    intro Z d s j hs hj
    exact RatBits.choose (Book.member (l.read s hs) (z.read s hs) hj) (.const _ 1) (.const _ 0)
  exact (a.div b).cong fun y => by simp

end RTable
end Holant.Channel.Filtration
