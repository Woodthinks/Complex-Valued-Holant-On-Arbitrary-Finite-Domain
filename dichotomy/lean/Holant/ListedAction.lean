import Holant.ListFirst
import Holant.ListedTransform

/-! Applying a local block gauge to a named word. -/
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


variable {t : ∀ x, ((S x).P (v x)).Label}
  {b : ∀ x, Frames (S x).K (Family (S x).K (S x).label)}
  (h : InputData enc S) (hv : Read enc (fun x => (S x).nodes) v)
include h hv

set_option maxHeartbeats 650000 in
theorem InputData.act
    (hb : Read enc (fun x => (S x).vertexFrames (v x)) (fun x =>
      localFrame (S x).pin (S x).label (S x).table (b x) (v x)))
    (ht : Read enc (fun x => (S x).localTable (v x)) t) :
    (order S).Val enc (fun x => Many.Local.act (S x).pin
      (gauge (S x).label (b x)) (S x).table (v x) (t x)) := by
  let a := fun x => Book.sigma ((S x).localTable (v x)) ((S x).atlas.cell (v x))
  let f := fun x (w : Σ r, ((S x).P (v x)).Cell r) =>
    Physical.word (S x).K (S x).pin (S x).label (v x) w.1 w.2 = t x
  have l : Listable enc a := list_sigma (h.node hv).labels (h.node hv).cells
  have he : ∀ x, ∃ i, f x i := by
    intro x
    obtain ⟨r,z,hz⟩ := word_surjective (S x).K (S x).pin (S x).label (v x) (t x)
    exact ⟨⟨r,z⟩,hz⟩
  let w := fun x => (a x).firstOf (f x) (he x)
  have hw : Read enc a w := by
    apply Book.select l he
    intro Y c r z hr hz
    exact Book.eq ((h.again r hr).word (hv.read r hr) (Book.first hz) (Book.second hz))
      (ht.read r hr)
  refine (h.transform_entry hv hb (Book.first hw) (Book.second hw)).cong fun x => ?_
  exact (Physical.transform (S x).pin (S x).label (S x).table (b x)
    (v x) (w x).1 (w x).2).trans (congrArg _ ((a x).first_valid (f x) (he x)))

end Data
end Holant.Channel.Filtration
