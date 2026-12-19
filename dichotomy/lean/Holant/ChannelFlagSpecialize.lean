import Holant.ChannelFlagExtension
import Holant.ChannelFlagTrack

/-!
# Descending a change of coordinates

The unknown matrix and its inverse are kept as independent arrays.
Only the two inverse equations and the equalities defining the action
need be specialized. This works in all characteristics.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)
open Extension

variable {L : Type} [Field L] (φ : K →+* L)

abbrev Slot (C D : Type) := C × Bool × D × D

def chart (g : Group L C D) : Slot C D → L :=
  fun a => Fiber.entry (g a.1) a.2.1 a.2.2.1 a.2.2.2

def under (y : Slot C D → L) (c : C) (a : Bool) : Matrix D D L :=
  Matrix.of fun i j => if a then y (c,true,j,i) else y (c,false,i,j)

omit [Fintype C] [DecidableEq C] in
theorem invert (g : Group L C D) (c : C) (a : Bool) :
    under (chart g) c a * under (chart g) c (!a) = 1 := by
  cases a
  · exact (g c).val_inv
  · exact (g c).inv_val

omit [Fintype C] [DecidableEq C] in
theorem invert_of_good (g : Group L C D) {y : Slot C D → K} (h : Good φ (chart g) y)
    (c : C) (a : Bool) : under y c a * under y c (!a) = 1 := by
  have e (a : Bool) (i j : D) : Tracks φ (chart g) y
      (under (chart g) c a i j) (under y c a i j) := by
    cases a
    · exact Tracks.input _ _ _ (c,false,i,j)
    · exact Tracks.input _ _ _ (c,true,j,i)
  ext i j
  have t : Tracks φ (chart g) y ((1 : Matrix D D L) i j) ((1 : Matrix D D K) i j) := by
    by_cases he : i = j
    · subst j
      simpa using Tracks.one φ (chart g) y
    · simpa [he] using Tracks.zero φ (chart g) y
  have p : Tracks φ (chart g) y
      ((under (chart g) c a * under (chart g) c (!a)) i j)
      ((under y c a * under y c (!a)) i j) := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Tracks.sum univ fun k => (e a i k).mul (e _ k j)
  exact p.eq t h (congrArg (fun M : Matrix D D L => M i j) (invert g c a))

theorem specialize_orbit [IsAlgClosed K] {f h : Tensor K C D} (e : Orbit (lift φ f) (lift φ h)) :
    Orbit f h := by
  obtain ⟨g,hg⟩ := e
  obtain ⟨y,hy⟩ := specialize φ (chart g)
  let u : Group K C D := fun c => ⟨under y c false,under y c true,
    invert_of_good φ g hy c false,invert_of_good φ g hy c true⟩
  refine ⟨u,?_⟩
  funext x
  have he (a : C × Bool) (z : Word C D) : Tracks φ (chart g) y
      (Fiber.entry (g a.1) a.2 (x a) (z a)) (Fiber.entry (u a.1) a.2 (x a) (z a)) := by
    rcases a with ⟨c,_|_⟩
    · exact Tracks.input _ _ _ (c,false,x (c,false),z (c,false))
    · exact Tracks.input _ _ _ (c,true,x (c,true),z (c,true))
  have hp : Tracks φ (chart g) y (act g (lift φ f) x) (act u f x) :=
    Tracks.sum univ fun z =>
      (Tracks.prod univ fun a => he a z).mul (Tracks.constant _ _ _ (f z))
  exact hp.eq (Tracks.constant _ _ _ (h x)) hy (congrFun hg x)


end Packed

end Holant.Channel.Filtration