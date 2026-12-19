import Holant.ListedCheck

/-! Pinning a chart and equating its incidence moments to the block records. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

variable {b : ∀ x, ((A x).G (v x)).Chart} {i : ∀ x, Program.Column (A x).G}
  {u : ∀ x, Program.Mark (A x).G}

theorem allowed (hu : Read enc (fun x => (A x).marks) u)
    (hv : Read enc (fun x => (A x).nodes) v) (hb : Read enc (fun x => (A x).charts (v x)) b) :
    Tests enc (fun x => Program.pin (A x).G (u x) (v x) (b x)) := by
  have t : Read enc (fun x => (A x).marks) (fun x => ⟨v x,b x⟩) := Book.bind hv hb
  apply ((Book.eq hv (Book.first hu)).not.or (Book.eq t hu)).iff
  intro x
  change (_ ∨ _) ↔ (v x = (u x).1 → HEq (b x) (u x).2)
  constructor
  · rintro (h|h) e
    · exact (h e).elim
    exact (Sigma.mk.inj h).2
  intro h
  by_cases e : v x = (u x).1
  · exact .inr (Sigma.ext e (h e))
  exact .inl e

def moment (A : Atlas) (v : A.W) (j : (A.G v).Occ)
    (t : Testers A.K (A.V ((A.G v).edge j))) (b : (A.G v).Chart) :
    Poly.Row (Program.Column A.G) :=
  ∑ k ∈ pivotsOf (b j) (test A.K t), Poly.atom (Program.wt A.G v b j k)

theorem Probe.moment_entry (h : Probe enc A) (hv : Read enc (fun x => (A x).nodes) v)
    (hb : Read enc (fun x => (A x).charts (v x)) b) (hi : Read enc (fun x => (A x).cols) i)
    {j : ∀ x, ((A x).G (v x)).Occ}
    {t : ∀ x, Testers (A x).K ((A x).V (((A x).G (v x)).edge (j x)))}
    (hj : Read enc (fun x => (A x).occ (v x)) j)
    (ht : Read enc (fun x => (A x).tests (((A x).G (v x)).edge (j x))) t) :
    Poly.Ints enc (fun x => (A x).moment (v x) (j x) (t x) (b x) (i x)) := by
  let f := fun x (k : ((A x).G (v x)).Idx (j x)) =>
    if k ∈ pivotsOf (b x (j x)) (test (A x).K (t x)) then
      Poly.atom (Program.wt (A x).G (v x) (b x) (j x) k) (i x) else 0
  have g := h.node id v (Builds.identity _) hv
  apply (Book.sum (g.indices id j (Builds.identity _) hj) (f := f) ?_).cong
  · intro x
    simp only [moment,Finset.sum_apply,f,← Finset.sum_filter]
    simp
  intro Y c r k hr hk
  have m := hv.read r hr
  have n := hb.read r hr
  have l := hj.read r hr
  exact (h.pivot r _ _ _ _ k hr m n l (ht.read r hr) hk).signed
    (atom (name_weight m n l hk) (hi.read r hr)) (.const _ 0)

def discrepancy (A : Atlas) (v : A.W) (j : (A.G v).Occ)
    (t : Testers A.K (A.V ((A.G v).edge j))) :
    Poly.Row (Program.Column A.G) :=
  (∑ b, A.moment v j t b) - Poly.atom (Program.entry A.G ((A.G v).edge j) t)

theorem Probe.delta (h : Probe enc A) (hv : Read enc (fun x => (A x).nodes) v)
    (hi : Read enc (fun x => (A x).cols) i)
    {j : ∀ x, ((A x).G (v x)).Occ}
    {t : ∀ x, Testers (A x).K ((A x).V (((A x).G (v x)).edge (j x)))}
    (hj : Read enc (fun x => (A x).occ (v x)) j)
    (ht : Read enc (fun x => (A x).tests (((A x).G (v x)).edge (j x))) t) :
    Poly.Ints enc (fun x => (A x).discrepancy (v x) (j x) (t x) (i x)) := by
  have g := h.node id v (Builds.identity _) hv
  simp only [discrepancy,Pi.sub_apply]
  refine Signed.sub (sum_at g.charts ?_) (atom (name_test (g.edge id j (.identity _) hj) ht) hi)
  intro Y c r b hr hb
  exact (h.read r hr).moment_entry (hv.read r hr) hb (hi.read r hr) (hj.read r hr) (ht.read r hr)

end Holant.Channel.Filtration.Atlas
