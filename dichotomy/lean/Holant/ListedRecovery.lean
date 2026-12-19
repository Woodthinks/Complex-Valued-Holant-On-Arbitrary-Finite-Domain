import Holant.ListedTransform
import Holant.ListedMatching
import Holant.ListedTrial

/-! Recovering a sorted local axis and all its rational heights at an occurrence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D) (s : LP.Solver) (u : Program.Mark d.P)

abbrev solution := Poly.optimalPoint s d.atlas.cols d.atlas.rows (d.atlas.markLP u)
abbrev wins := Program.Witness d.P u (d.atlas.marked s u)
abbrev Y := Program.recovered d.P (d.atlas.marked s u)

variable (v : d.W) (j : (d.P v).Occ)

def matchAt (B : Law.Axis d.K (Family d.K d.label ((d.P v).edge j)))
    (b : (d.P v).Chart) := FrameBook.align B (b j)

def slope (B : Law.Axis d.K (Family d.K d.label ((d.P v).edge j))) :=
  (d.P v).coefficients (d.solution s u (Program.scale d.P))
    (fun b i k => d.solution s u (Program.wt d.P v b i k)) j (d.matchAt v j B)

def pick := Trial.choice (d.flag ((d.P v).edge j)) (d.slope s u v j)
  (d.origin ((d.P v).edge j))

def levelAt := Trial.averages (d.slope s u v j) (d.pick s u v j)

omit [Nonempty D] in
theorem feasible : Poly.Feasible (Program.matrix d.P (Program.pin d.P u)) (d.atlas.marked s u) :=
  (Poly.maximal s d.atlas.cols d.atlas.rows (d.atlas.markLP u)).1

set_option maxHeartbeats 650000 in
omit [Nonempty D] in
theorem pick_spec (hu : d.wins s u) :
    Sorted (d.Y s u ((d.P v).edge j)) (d.pick s u v j).1 ∧
    ∀ i, (d.Y s u ((d.P v).edge j)).ht ((d.pick s u v j).1 i) = d.levelAt s u v j i := by
  have h := d.feasible s u
  have r := (Program.matrix_iff.mp h v).1
  have t := Trial.choice_spec (d.flag ((d.P v).edge j)) (d.slope s u v j)
    (d.origin ((d.P v).edge j))
  refine Patch.Distribution.selected (x := fun b i k => d.solution s u (Program.wt d.P v b i k))
    r (Program.witness_scale h hu) j (d.matchAt v j) (fun _ _ => FrameBook.align_spec _ _) t.1 ?_
  exact fun C a => t.2 (C,a)

end Data
end Holant.Channel.Filtration
