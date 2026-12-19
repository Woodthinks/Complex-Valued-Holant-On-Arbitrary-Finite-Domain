import Holant.ListedSquare

/-! Polynomial access to local axes, test vectors and changes of basis. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.FrameBook
open Matrix Module Oracle Oracle.Book
open scoped Classical
namespace Small

variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K}
  {n : X → ℕ} {i j : ∀ x, Fin (n x)}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module (K x) (V x)]
  (b : ∀ x, Basis (Fin (n x)) (K x) (V x)) {c : ∀ x, Basis (Fin (n x)) (K x) (V x)}
  {t : ∀ x, Fin (n x) → V x}
  (h : Small enc e n)
include h

theorem frames : Listable enc (fun x => basis (e.names x) (b x)) := by
  apply list_transport
  apply list_subset (list_prod h.mat h.mat)
  intro Y code r z hr hz
  exact (h.read r hr).inverse hz

theorem tuples : Listable enc (fun x => testers (e.names x) (b x)) := by
  obtain ⟨N,hN⟩ := h.bound
  apply list_functions (list_fin h.size) (N := N)
  · intro x
    simpa [fin,ofEquiv] using hN x
  intro Y code r _ hr _
  exact list_transport (h.vec.read r hr) _

theorem transition (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (hi : Counts enc (fun x => (i x).val)) (hj : Counts enc (fun x => (j x).val)) :
    e.Val enc (fun x => (c x).repr (b x (j x)) (i x)) ∧
      e.Val enc (fun x => (b x).repr (c x (j x)) (i x)) := by
  have g : Read enc (fun x => pairs (e.names x) (n x))
      (fun x => ((c x).toMatrix (b x),(b x).toMatrix (c x))) := hc
  exact ⟨h.entry (i := i) (j := j) (Book.left g) hi hj,
    h.entry (i := i) (j := j) (Book.right g) hi hj⟩

theorem delta (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (hi : Counts enc (fun x => (i x).val)) (hj : Counts enc (fun x => (j x).val))
    {d : X → Bool} (hd : Tests enc d) :
    e.Val enc (fun x => change (d x) (b x) (c x) (i x) (j x)) :=
  Oracle.Index.Item.choose (hd.map (· = true))
    (h.transition b (i := j) (j := i) hc hj hi).2
    (h.transition b (i := i) (j := j) hc hi hj).1

theorem testentry (ht : Read enc (fun x => testers (e.names x) (b x)) t)
    (hi : Counts enc (fun x => (i x).val)) (hj : Counts enc (fun x => (j x).val)) :
    e.Val enc (fun x => (b x).repr (t x (j x)) (i x)) := by
  have g := Book.lookup (list_fin h.size) (i := j) ht hj
  exact h.digit (i := i) (z := fun x => (b x).equivFun (t x (j x))) g hi

theorem transformed (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (ht : Read enc (fun x => testers (e.names x) (b x)) t)
    (hi : Counts enc (fun x => (i x).val)) (hj : Counts enc (fun x => (j x).val)) :
    e.Val enc (fun x => (c x).repr (t x (j x)) (i x)) := by
  refine (h.ops.total (list_fin h.size) (f := fun x k =>
    (c x).repr (b x k) (i x) * (b x).repr (t x (j x)) k) ?_).cong
      fun x => (c x).sum_repr_mul_repr (b x) _ _
  intro Y d r k hr hk
  have p := h.read r hr
  exact p.ops.mul
    (p.transition (i := fun y => i (r y)) (j := k) (fun y => b (r y)) (hc.read r hr) (hi.read r hr) hk).1
    (p.testentry (i := k) (j := fun y => j (r y)) (fun y => b (r y)) (ht.read r hr) hk (hj.read r hr))

end Small
end Holant.Channel.Filtration.FrameBook
