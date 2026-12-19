import Holant.ListedFrame

/-! Enumerating all inverse pairs in dimension bounded independently of the instance. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.FrameBook
open Matrix Module Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K}
  {n : X → ℕ} {i j : ∀ x, Fin (n x)}

structure Small (enc : X → Word) (e : Oracle.Index K) (n : X → ℕ) : Prop where
  ops : e.Algebra enc
  size : Counts enc n
  bound : ∃ N, ∀ x, n x ≤ N

namespace Small

variable (h : Small enc e n)
include h

theorem read (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Small code (e.pull r) (n ∘ r) := by
  obtain ⟨N,hN⟩ := h.bound
  exact ⟨h.ops.read r hr,h.size.read r hr,N,fun y => hN (r y)⟩

theorem vec : Listable enc (fun x => lines (e.names x) (n x)) := by
  obtain ⟨N,hN⟩ := h.bound
  apply list_functions (list_fin h.size) (N := N) _ (fun r _ hr _ =>
    (list_index e h.ops.clock).read r hr)
  intro x
  simpa [fin,ofEquiv] using hN x

theorem mat : Listable enc (fun x => square (e.names x) (n x)) := by
  obtain ⟨N,hN⟩ := h.bound
  apply list_transport
  apply list_functions (list_fin h.size) (N := N) _ (fun r _ hr _ => h.vec.read r hr)
  intro x
  simpa [fin,ofEquiv] using hN x

theorem digit {z : ∀ x, Fin (n x) → K x}
    (hz : Read enc (fun x => lines (e.names x) (n x)) z)
    (hi : Counts enc (fun x => (i x).val)) : e.Val enc (fun x => z x (i x)) :=
  Book.lookup (list_fin h.size) hz (i := i) hi

theorem entry {z : ∀ x, Matrix (Fin (n x)) (Fin (n x)) (K x)}
    (hz : Read enc (fun x => square (e.names x) (n x)) z)
    (hi : Counts enc (fun x => (i x).val)) (hj : Counts enc (fun x => (j x).val)) :
    e.Val enc (fun x => z x (i x) (j x)) := by
  have ht : Read enc (fun x => functions (fin (n x)) (fun _ => lines (e.names x) (n x)))
      (fun x => Matrix.of.symm (z x)) := hz
  exact h.digit (i := j) (Book.lookup (list_fin h.size) ht (i := i) hi) hj

theorem inverse {z : ∀ x, Matrix (Fin (n x)) (Fin (n x)) (K x) ×
      Matrix (Fin (n x)) (Fin (n x)) (K x)}
    (hz : Read enc (fun x => pairs (e.names x) (n x)) z) :
    Tests enc (fun x => Good (z x)) := by
  let f := fun x (i j : Fin (n x)) => ((z x).1 * (z x).2) i j =
    (1 : Matrix (Fin (n x)) (Fin (n x)) (K x)) i j
  apply (Book.all (list_fin h.size) (f := fun x i => ∀ j, f x i j) ?_).iff
  · exact fun _ => ⟨fun g => Matrix.ext g,fun g i j => congrArg (fun m => m i j) g⟩
  intro Y c r i hr hi
  apply Book.all (list_fin (h.size.read r hr)) (f := fun y j => f (r y) (i y) j)
  intro Z d s j hs hj
  let t := r ∘ s
  have p := hr.read s hs
  have k := h.read t p
  have u := hi.read s hs
  have l := list_fin k.size
  have a := (Book.left hz).read t p
  have b := (Book.right hz).read t p
  simp only [f,Matrix.mul_apply,Matrix.one_apply]
  refine Oracle.Index.Item.eq (e := e.pull t)
    (k.ops.total l ?_) (Oracle.Index.Item.choose (Book.eq u hj) k.ops.one k.ops.zero)
  intro W o q m hq hm
  have g := k.read q hq
  exact g.ops.mul (g.entry (i := fun w => i (s (q w))) (j := m)
    (a.read q hq) (u.read q hq) hm) (g.entry (i := m) (j := fun w => j (q w))
    (b.read q hq) hm (hj.read q hq))

end Small
end Holant.Channel.Filtration.FrameBook
