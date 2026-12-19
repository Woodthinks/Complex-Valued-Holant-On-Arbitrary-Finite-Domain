import Holant.ListedBasis

/-! Deciding pivot incidence by a bounded-dimensional span search. -/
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

theorem combination (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (ht : Read enc (fun x => testers (e.names x) (b x)) t)
    {w : ∀ x, Fin (n x) → K x} (hw : Read enc (fun x => lines (e.names x) (n x)) w)
    (hi : Counts enc (fun x => (i x).val)) :
    e.Val enc (fun x => (c x).repr (∑ j, w x j • t x j) (i x)) := by
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  refine h.ops.total (list_fin h.size) ?_
  intro Y d r j hr hj
  have p := h.read r hr
  exact p.ops.mul (p.digit (i := j) (hw.read r hr) hj)
    (p.transformed (i := fun y => i (r y)) (j := j) (fun y => b (r y))
      (hc.read r hr) (ht.read r hr) (hi.read r hr) hj)

theorem leads (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (ht : Read enc (fun x => testers (e.names x) (b x)) t)
    {w : ∀ x, Fin (n x) → K x} (hw : Read enc (fun x => lines (e.names x) (n x)) w)
    (hi : Counts enc (fun x => (i x).val)) :
    Tests enc (fun x => Leads (c x) (∑ j, w x j • t x j) (i x)) := by
  refine (((h.combination b (i := i) hc ht hw hi).eq h.ops.zero).not).and ?_
  apply Book.all (list_fin h.size)
  intro Y d r j hr hj
  have p := h.read r hr
  have g := p.combination (fun y => b (r y)) (i := j)
    (hc.read r hr) (ht.read r hr) (hw.read r hr) hj
  have m := Unary.le (n := fun y => (j y).val) (m := fun y => (i (r y)).val) hj (hi.read r hr)
  exact ((g.eq p.ops.zero).or m).iff fun _ => by tauto

theorem pivot (hc : Read enc (fun x => basis (e.names x) (b x)) c)
    (ht : Read enc (fun x => testers (e.names x) (b x)) t)
    (hi : Counts enc (fun x => (i x).val)) :
    Tests enc (fun x => i x ∈ pivotsOf (c x) (Submodule.span (K x) (Set.range (t x)))) := by
  apply (Book.any h.vec (f := fun x w => Leads (c x) (∑ j, w j • t x j) (i x)) ?_).iff
  · exact fun _ => (pivot_iff _ _ _).symm
  intro Y d r w hr hw
  exact (h.read r hr).leads (fun y => b (r y)) (i := fun y => i (r y))
    (hc.read r hr) (ht.read r hr) hw (hi.read r hr)

end Small
end Holant.Channel.Filtration.FrameBook
