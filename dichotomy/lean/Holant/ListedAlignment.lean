import Holant.ListedBasis
import Holant.ListPermutation

/-! Testing relative positions of local bases by entry tests. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.FrameBook
open Matrix Module Oracle Oracle.Book
open scoped Classical

variable {F U : Type} [Field F] [AddCommGroup U] [Module F U] {m : ℕ}

theorem refines_iff (b d : Basis (Fin m) F U) (p : Equiv.Perm (Fin m)) :
    Refines b d p ↔ ∀ i j,
      (b.repr (d i) j ≠ 0 → j ≤ p i) ∧ (d.repr (b j) i ≠ 0 → p i ≤ j) :=
  ⟨fun h i j => ⟨h.forward i j,h.backward i j⟩,
    fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩⟩

namespace Small

variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K}
  {n : X → ℕ} {i j : ∀ x, Fin (n x)}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module (K x) (V x)]
  (b : ∀ x, Basis (Fin (n x)) (K x) (V x)) {c : ∀ x, Basis (Fin (n x)) (K x) (V x)}
  {t : ∀ x, Fin (n x) → V x}
  (h : Small enc e n)
include h

variable {d : ∀ x, Basis (Fin (n x)) (K x) (V x)}
    {p : ∀ x, Equiv.Perm (Fin (n x))}

theorem relative (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (hd : Read enc (fun x => basis (e.names x) (b x)) d)
    (hi : Counts enc (fun x => (i x).val)) (hj : Counts enc (fun x => (j x).val)) :
    e.Val enc (fun x => (c x).repr (d x (j x)) (i x)) := by
  refine (h.ops.total (list_fin h.size) (f := fun x k =>
    (c x).repr (b x k) (i x) * (b x).repr (d x (j x)) k) ?_).cong
      fun x => (c x).sum_repr_mul_repr (b x) _ _
  intro Y o r k hr hk
  have g := h.read r hr
  exact g.ops.mul
    (g.transition (i := fun y => i (r y)) (j := k) (fun y => b (r y)) (hc.read r hr) (hi.read r hr) hk).1
    (g.transition (i := k) (j := fun y => j (r y)) (fun y => b (r y)) (hd.read r hr) hk (hj.read r hr)).2

theorem refinement (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (hd : Read enc (fun x => basis (e.names x) (b x)) d)
    (hp : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Read code (fun y => fin (n (r y))) i →
      Read code (fun y => fin (n (r y))) (fun y => p (r y) (i y))) :
    Tests enc (fun x => Refines (c x) (d x) (p x)) := by
  simp only [refines_iff]
  apply Book.all (list_fin h.size)
  intro Y o r i hr hi
  have a := hp r i hr hi
  apply Book.all (list_fin (h.size.read r hr))
  intro Z z s j hs hj
  let q := r ∘ s
  have m := hr.read s hs
  have k := h.read q m
  have u := k.relative (fun y => b (q y)) (i := j) (j := fun y => i (s y))
    (hc.read q m) (hd.read q m) hj (hi.read s hs)
  have w := k.relative (fun y => b (q y)) (i := fun y => i (s y)) (j := j)
    (hd.read q m) (hc.read q m) (hi.read s hs) hj
  have y : Counts z (fun x => (p (q x) (i (s x))).val) := a.read s hs
  have t : Counts z (fun x => (j x).val) := hj
  exact ((u.eq k.ops.zero).not.imp (t.le y)).and ((w.eq k.ops.zero).not.imp (y.le t))

theorem permutations : Listable enc (fun x => (fin (n x)).perms) := by
  obtain ⟨N,hN⟩ := h.bound
  apply list_perms (list_fin h.size) (N := N)
  intro x
  simpa [fin,ofEquiv] using hN x

theorem aligned (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (hd : Read enc (fun x => basis (e.names x) (b x)) d)
    (hp : Read enc (fun x => (fin (n x)).perms) p) :
    Tests enc (fun x => Aligned (c x) (d x) (p x)) := by
  unfold Aligned
  apply Book.any (h.frames b)
  intro Y o r a hr ha
  apply Book.any (h.permutations.read r hr)
  intro Z z s t hs ht
  let q := r ∘ s
  have m := hr.read s hs
  have k := h.read q m
  refine (k.refinement (fun y => b (q y)) (p := t) (hc.read q m) (ha.read s hs) ?_).and
    (k.refinement (fun y => b (q y)) (p := fun y => (t y).trans (p (q y)))
      (hd.read q m) (ha.read s hs) ?_)
  · exact fun f _ hf hi => Book.image (list_fin (k.size.read f hf)) (ht.read f hf) hi
  intro T code f j hf hj
  have g := list_fin (k.size.read f hf)
  exact Book.image g (p := fun y => p (q (f y))) (t := fun y => t (f y) (j y)) (hp.read (q ∘ f) (m.read f hf)) (Book.image g (ht.read f hf) hj)

end Small
end Holant.Channel.Filtration.FrameBook
