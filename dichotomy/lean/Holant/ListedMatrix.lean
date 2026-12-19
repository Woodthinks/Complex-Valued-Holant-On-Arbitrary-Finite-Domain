import Holant.ListedMoment

/-! The variable-size local LP, including a prescribed chart. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

variable {b : ∀ x, ((A x).G (v x)).Chart} {i : ∀ x, Program.Column (A x).G}
  {u : ∀ x, Program.Mark (A x).G}

def normal (A : Atlas) (v : A.W) : Poly.Row (Program.Column A.G) :=
  (∑ b, Poly.atom (Program.mass A.G v b)) - Poly.atom (Program.scale A.G)

theorem Catalog.mass (h : Catalog enc A) (hv : Read enc (fun x => (A x).nodes) v)
    (hi : Read enc (fun x => (A x).cols) i) :
    Poly.Ints enc (fun x => (A x).normal (v x) (i x)) := by
  have g := h.node id v (Builds.identity _) hv
  simp only [normal,Pi.sub_apply]
  refine Signed.sub (sum_at g.charts ?_) (atom (name_one enc A) hi)
  intro Y c r b hr hb
  exact atom (name_mass (hv.read r hr) hb) (hi.read r hr)

set_option maxHeartbeats 800000 in
theorem Probe.row (h : Probe enc A) (hu : Read enc (fun x => (A x).marks) u)
    (hv : Read enc (fun x => (A x).nodes) v) (hi : Read enc (fun x => (A x).cols) i)
    {t : ∀ x, ((A x).G (v x)).Constraint} (ht : Read enc (fun x => (A x).localRows (v x)) t) :
    Poly.Ints enc (fun x => (A x).markLP (u x) ⟨v x,t x⟩ (i x)) := by
  unfold localRows at ht
  simp only [markLP,Program.matrix,Patch.rows]
  apply casesInt ht
  · intro Y c r s hr hs e
    simp only [e,Sum.elim_inl]
    exact polar (Book.known hs) ((h.toCatalog.read r hr).mass (hv.read r hr) (hi.read r hr))
  intro Y c r a hr ha e
  simp only [e,Sum.elim_inr]
  apply casesInt ha
  · intro Z d s t hs ht f
    have p := hr.read s hs
    simp only [f,Sum.elim_inl]
    have k := Book.second ht
    exact polar (Book.known (Book.right k)) ((h.read (r ∘ s) p).delta
      (hv.read (r ∘ s) p) (hi.read (r ∘ s) p) (Book.first ht) (Book.left k))
  intro Z d s t hs ht f
  simp only [f,Sum.elim_inr]
  have g := Book.left ht
  apply casesInt (Book.right ht)
  · intro W c' q z hq _ j
    let m := r ∘ s ∘ q
    have p := (hr.read s hs).read q hq
    have k := hv.read m p
    have l := g.read q hq
    simp only [j,Sum.elim_inl,ite_apply,Pi.zero_apply,Pi.neg_apply]
    exact (allowed (hu.read m p) k l).signed (.const _ 0)
      (atom (name_mass k l) (hi.read m p)).neg
  intro W c' q z hq hz j
  have p := (hr.read s hs).read q hq
  let m := r ∘ s ∘ q
  simp only [j,Sum.elim_inr]
  exact (h.read m p).check (hv.read m p) (g.read q hq) (hi.read m p) hz

theorem Probe.matrix (h : Probe enc A) (hu : Read enc (fun x => (A x).marks) u) :
    Poly.Given enc (fun x => (A x).cols) (fun x => (A x).rows)
      (fun x => (A x).markLP (u x)) := by
  refine ⟨h.toCatalog.cols,h.toCatalog.rows,?_⟩
  intro Y c r t i hr ht hi
  exact (h.read r hr).row (hu.read r hr) (Book.first ht) hi (Book.second ht)

end Holant.Channel.Filtration.Atlas
