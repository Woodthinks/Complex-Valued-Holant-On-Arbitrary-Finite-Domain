import Holant.MachineFieldVectors
import Holant.MachineFieldBasis

/-!
# Exhaustive search for a field presentation

A multiplication tensor is checked for a neutral element, symmetry,
associativity and inverses. Distributivity and scalar bilinearity
are built into the tensor representation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Extension
variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K} {n : ℕ}
variable [∀ x, Field (K x)] {t : ∀ x, Table n (K x)} (g : e.RingOps false (fun _ => True) enc)

omit [∀ x, Field (K x)] in
theorem TableItem.lift {Y : Type} {code : Y → Word} (h : TableItem enc e t) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    TableItem code (e.pull r) (fun y => t (r y)) := h.read r hr

omit [∀ x, Field (K x)] in
theorem VectorItem.lift {Y : Type} {code : Y → Word} {v : ∀ x, Vec n (K x)}
    (h : VectorItem enc e v) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    VectorItem code (e.pull r) (fun y => v (r y)) := h.read r hr

include g

theorem test (h : TableItem enc e t) : Tests enc (fun x => Valid (t x)) := by
  have c := Index.power_clock g.clock n
  have z := zero g n
  have u := unit g h
  refine (u.eq z).not.and (Known.and ?_ (Known.and ?_ (Known.and ?_ ?_)))
  · apply (e.power n).every _ c
    intro Y src r v hr hv
    exact (times (g.read r hr) (h.lift r hr) (u.lift r hr) hv).eq hv
  · apply (e.power n).every _ c
    intro Y src r v hr hv
    have f := g.read r hr
    apply ((e.pull r).power n).every _ (c.read r hr)
    intro Z inp a w ha hw
    have b := f.read a ha
    have j := h.lift (r ∘ a) (hr.read _ ha)
    have y : VectorItem inp ((e.pull r).pull a) (fun z => v (a z)) := hv.read a ha
    exact (times b j y hw).eq (times b j hw y)
  · apply (e.power n).every _ c
    intro Y src r v hr hv
    apply ((e.pull r).power n).every _ (c.read r hr)
    intro Z inp a w ha hw
    have b := hr.read a ha
    apply ((e.pull (r ∘ a)).power n).every _ (c.read _ b)
    intro T code s k hs hk
    have j := b.read s hs
    have l := h.lift (r ∘ a ∘ s) j
    have f := g.read (r ∘ a ∘ s) j
    have p : VectorItem code (e.pull (r ∘ a ∘ s)) (fun i => v (a (s i))) :=
      hv.read (a ∘ s) (ha.read s hs)
    have q : VectorItem code (e.pull (r ∘ a ∘ s)) (fun i => w (s i)) := hw.read s hs
    exact (times f l (times f l p q) hk).eq (times f l p (times f l q hk))
  · apply (e.power n).every _ c
    intro Y src r v hr hv
    apply (hv.eq (z.read r hr)).or
    apply ((e.pull r).power n).existsSome _ (c.read r hr)
    intro Z inp a w ha hw
    have j := hr.read a ha
    have f := g.read (r ∘ a) j
    have y : VectorItem inp (e.pull (r ∘ a)) (fun z => v (a z)) := hv.read a ha
    exact (times f (h.lift (r ∘ a) j) y hw).eq (u.lift (r ∘ a) j)

theorem search (n : ℕ) (ex : ∀ x, ∃ t : Table n (K x), Valid t) :
    ∃ t : ∀ x, Table n (K x), TableItem enc e t ∧ ∀ x, Valid (t x) := by
  let j := tables e n
  have a : TableItem (j.inspect enc) (e.pull Sigma.fst)
      (fun y : (x : X) × Table n (K x) => y.2) := j.element
  have v := test (K := fun y : (x : X) × Table n (K x) => K y.1)
    (g.read Sigma.fst j.origin) a
  exact j.witness (fun _ => Valid) (clock g n) v ex

end Holant.Oracle.Extension
