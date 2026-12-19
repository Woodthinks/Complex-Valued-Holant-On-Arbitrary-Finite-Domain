import Holant.ListedRecovery

/-! Bit algorithms for the rational coordinates of recovered flags. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable {u : ∀ x, Program.Mark (S x).P} {j : ∀ x, ((S x).P (v x)).Occ}
  (s : LP.Solver) (h : InputData enc S)
  (hu : Read enc (fun x => (S x).atlas.marks) u)
  (hv : Read enc (fun x => (S x).nodes) v)
  (hj : Read enc (fun x => (S x).occurrences (v x)) j)
include h hu hv hj

set_option maxHeartbeats 750000 in
theorem InputData.slope_bits {B : ∀ x, Law.Axis (S x).K
    (Family (S x).K (S x).label (((S x).P (v x)).edge (j x)))}
    (hb : Read enc (fun x => (S x).flag (((S x).P (v x)).edge (j x))) B) :
    RTable enc (fun x => (S x).dim (((S x).P (v x)).edge (j x)))
      (fun x => (S x).slope s (u x) (v x) (j x) (B x)) := by
  have a := h.small (h.home hv hj)
  have c := h.node hv
  have r₀ := (h.probe.matrix hu).optimal s (Atlas.name_one enc _)
  refine ⟨a.size,?_⟩
  intro Y code r i hr hi
  unfold slope Patch.coefficients
  refine RatBits.div ?_ (r₀.read r hr)
  apply Book.ratSum (c.charts.read r hr)
  intro Z z t b ht hb'
  let q := r ∘ t
  have hq := hr.read t ht
  have g := h.again q hq
  have j' := hj.read q hq
  have k := Book.lookup (c.occ.read q hq) hb' j'
  have p := a.read q hq
  have m := p.matching (fun y => (S (q y)).origin (((S (q y)).P (v (q y))).edge (j (q y))))
    (hb.read q hq) k
  have l := Book.image (list_fin p.size) m (hi.read t ht)
  have w := Atlas.name_weight (A := fun y => (S (q y)).atlas) (hv.read q hq) hb' j' l
  exact (g.probe.matrix (hu.read q hq)).optimal s w

set_option maxHeartbeats 750000 in
theorem InputData.recover :
    Read enc (fun x => (S x).flag (((S x).P (v x)).edge (j x)))
      (fun x => ((S x).pick s (u x) (v x) (j x)).1) ∧
    RTable enc (fun x => (S x).dim (((S x).P (v x)).edge (j x)))
      (fun x => (S x).levelAt s (u x) (v x) (j x)) := by
  have a := h.small (h.home hv hj)
  obtain ⟨N,m⟩ := a.bound
  let b := fun x => (S x).origin (((S x).P (v x)).edge (j x))
  refine Trial.choose (f := fun x => (S x).slope s (u x) (v x) (j x))
    (a.frames b) a.size m b ?_
  intro Y code r i hr hi
  exact (h.again r hr).slope_bits s (hu.read r hr) (hv.read r hr) (hj.read r hr) hi

end Data
end Holant.Channel.Filtration
