import Holant.ListedNames
import Holant.ListedProbe

/-! Compiling local mass bounds, ordering gaps and supported cells. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

variable {b : ∀ x, ((A x).G (v x)).Chart} {i : ∀ x, Program.Column (A x).G}
  {u : ∀ x, Program.Mark (A x).G}

theorem casesInt {U V : X → Type} {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)}
    {t : ∀ x, U x ⊕ V x} {f : X → ℤ}
    (h : Read enc (fun x => Book.union (a x) (b x)) t)
    (hl : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) v →
      (∀ y, t (r y) = Sum.inl (v y)) → Poly.Ints code (fun y => f (r y)))
    (hr : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, V (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => b (r y)) v →
      (∀ y, t (r y) = Sum.inr (v y)) → Poly.Ints code (fun y => f (r y))) :
    Poly.Ints enc f :=
  Signed.obtain_code (Book.elim h (fun r v p q e => (hl r v p q e).build)
    (fun r v p q e => (hr r v p q e).build))

theorem idx_le {j : ∀ x, ((A x).G (v x)).Occ}
    {p q : ∀ x, ((A x).G (v x)).Idx (j x)}
    (hp : Read enc (fun x => (A x).idx (v x) (j x)) p)
    (hq : Read enc (fun x => (A x).idx (v x) (j x)) q) :
    Tests enc (fun x => p x ≤ q x) :=
  Unary.le (n := fun x => (p x).val) (m := fun x => (q x).val) hp hq

def checkRow (A : Atlas) (v : A.W) (b : (A.G v).Chart) (t : (A.G v).Check) :=
  (A.G v).check b (Poly.atom (Program.mass A.G v b))
    (fun j k => Poly.atom (Program.wt A.G v b j k)) t

theorem Probe.cell_check (h : Probe enc A) (hv : Read enc (fun x => (A x).nodes) v)
    (hb : Read enc (fun x => (A x).charts (v x)) b) (hi : Read enc (fun x => (A x).cols) i)
    {t : ∀ x, ((A x).G (v x)).Label} {z : ∀ x, ((A x).G (v x)).Cell (t x)}
    (ht : Read enc (fun x => (A x).labels (v x)) t)
    (hz : Read enc (fun x => (A x).cell (v x) (t x)) z) :
    Poly.Ints enc (fun x => (A x).checkRow (v x) (b x) (.inr (.inr (.inr ⟨t x,z x⟩))) (i x)) := by
  have w := h.node id v (Builds.identity _) hv
  simp only [checkRow,Patch.check,Sum.elim_inr,ite_apply,Pi.zero_apply]
  refine (h.enabled id v b t z (Builds.identity _) hv hb ht hz).signed (Signed.neg ?_) (.const _ 0)
  apply sum_at w.pos
  intro Z d r j hr hj
  apply polar (w.sign r j hr hj)
  have g := w.pick r _ j hr (ht.read r hr) hj
  have q := Book.lookup (w.pos.read r hr) (hz.read r hr) hj
  exact atom (name_weight (hv.read r hr) (hb.read r hr) g q) (hi.read r hr)

set_option maxHeartbeats 650000 in
theorem Probe.check (h : Probe enc A) (hv : Read enc (fun x => (A x).nodes) v)
    (hb : Read enc (fun x => (A x).charts (v x)) b) (hi : Read enc (fun x => (A x).cols) i)
    {t : ∀ x, ((A x).G (v x)).Check} (ht : Read enc (fun x => (A x).localChecks (v x)) t) :
    Poly.Ints enc (fun x => (A x).checkRow (v x) (b x) (t x) (i x)) := by
  unfold localChecks at ht
  apply casesInt ht
  · intro Y c r _ hr _ e
    simp only [e,checkRow,Patch.check,Sum.elim_inl]
    exact atom (name_mass (hv.read r hr) (hb.read r hr)) (hi.read r hr)
  intro Y c r a hr ha e
  simp only [e]
  apply casesInt ha
  · intro Z d s t hs ht f
    have p := hr.read s hs
    have l := hv.read (r ∘ s) p
    have k := hb.read (r ∘ s) p
    have g := hi.read (r ∘ s) p
    simp only [f,checkRow,Patch.check,Sum.elim_inr,Sum.elim_inl,Pi.add_apply]
    exact (atom (name_mass l k) g).add (polar (Book.known (Book.right (Book.second ht)))
      (atom (name_weight l k (Book.first ht) (Book.left (Book.second ht))) g))
  intro Z d s t hs ht f
  simp only [f]
  apply casesInt ht
  · intro W c' q z hq hz g
    have p := (hr.read s hs).read q hq
    let m := r ∘ s ∘ q
    have j := Book.first hz
    have kl := Book.second hz
    have k := Book.left kl
    have l := Book.right kl
    simp only [g,checkRow,Patch.check,Sum.elim_inr,Sum.elim_inl,ite_apply,Pi.zero_apply,Pi.sub_apply]
    exact (idx_le k l).signed
      ((atom (name_weight (hv.read m p) (hb.read m p) j l) (hi.read m p)).sub
       (atom (name_weight (hv.read m p) (hb.read m p) j k) (hi.read m p))) (.const _ 0)
  intro W c' q z hq hz g
  have p := (hr.read s hs).read q hq
  let m := r ∘ s ∘ q
  simp only [g]
  exact (h.read m p).cell_check (hv.read m p) (hb.read m p) (hi.read m p)
    (Book.first hz) (Book.second hz)

end Holant.Channel.Filtration.Atlas
