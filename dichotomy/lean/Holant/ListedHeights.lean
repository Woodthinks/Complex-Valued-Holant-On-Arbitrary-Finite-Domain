import Holant.ListedPort

/-! Uniform compilation of each recovered block and each rational coordinate. -/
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

variable {u : ∀ x, Program.Mark (S x).P} {c : ∀ x, (S x).C} {a : X → D}
  (s : LP.Solver) (h : InputData enc S)
  (hu : Read enc (fun x => (S x).atlas.marks) u)
include h
include hu

theorem InputData.portView_bits
    (hv : Read enc (fun x => (S x).nodes) v)
    {j : ∀ x, ((S x).P (v x)).Occ}
    (hj : Read enc (fun x => (S x).occurrences (v x)) j)
    (g : ∀ x, ((S x).P (v x)).edge (j x) = e x) :
    Read enc (fun x => (S x).flag (e x)) (fun x => ((S x).portView s (u x) (v x) (j x) (e x) (g x)).1) ∧
    RTable enc (fun x => (S x).dim (e x))
      (fun x => ((S x).portView s (u x) (v x) (j x) (e x) (g x)).2) := by
  have q := funext g
  subst e
  exact h.recover s hu hv hj

theorem InputData.chart (he : Read enc (fun x => (S x).atlas.blocks) e) :
    Read enc (fun x => (S x).flag (e x)) (fun x => (S x).frames s (u x) (e x)) ∧
    RTable enc (fun x => (S x).dim (e x)) (fun x => ((S x).view s (u x) (e x)).2) := by
  have w := h.port (Book.left he)
  exact h.portView_bits s hu (Book.first w) (Book.join (Book.second w) (Book.right he))
    (fun x => (S x).incident_eq (e x))

theorem InputData.height_bits (hc : Read enc (fun x => (S x).wires) c) (ha : Tests enc a) :
    RatBits enc (fun x => (S x).height s (u x) (c x) (a x)) := by
  have n := h.number hc ha
  have t := h.chart s hu (Book.join hc (Book.fixed_read n.1))
  exact t.2.entry id _ (Builds.identity _) n.2

theorem InputData.local_frames (hv : Read enc (fun x => (S x).nodes) v) :
    Read enc (fun x => (S x).vertexFrames (v x)) (fun x =>
      localFrame (S x).pin (S x).label (S x).table ((S x).frames s (u x)) (v x)) := by
  apply Book.tabulate (h.node hv).occ
  intro Y code r j hr hj
  have k := h.again r hr
  exact (k.chart s (hu.read r hr) (k.home (hv.read r hr) hj)).1

end Data
end Holant.Channel.Filtration
