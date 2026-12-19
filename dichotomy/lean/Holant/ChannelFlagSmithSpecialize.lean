import Holant.ChannelFlagSpecialize

/-!
# Specialization of simultaneous limits

The two changes of frame are included in a single polynomial chart.
Initial forms are coordinate restrictions and admissibility only asks
for prescribed zero coefficients. Both conditions survive specialization.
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

theorem specialize_common [IsAlgClosed K] {f h : Tensor K C D} {t : Tensor L C D}
    (hf : Step (lift φ f) t) (hh : Step (lift φ h) t) :
    ∃ u, Step f u ∧ Step h u := by
  obtain ⟨g,w,hg,rfl⟩ := hf
  obtain ⟨q,v,hq,e⟩ := hh
  let z := fun (a : Bool) => if a then q else g
  let G : Group L (Bool × C) D := fun a => z a.1 a.2
  obtain ⟨y,hy⟩ := specialize φ (chart G)
  let b : Bool → Group K C D := fun a c =>
    ⟨under y (a,c) false,under y (a,c) true,
      invert_of_good φ G hy (a,c) false,invert_of_good φ G hy (a,c) true⟩
  have ha (a : Bool) (F : Tensor K C D) (x : Word C D) :
      Tracks φ (chart G) y (act (z a) (lift φ F) x) (act (b a) F x) := by
    refine Tracks.sum univ fun r => Tracks.mul ?_ (Tracks.constant _ _ _ (F r))
    refine Tracks.prod univ fun i => ?_
    rcases i with ⟨c,_|_⟩
    · exact Tracks.input _ _ _ ((a,c),false,x (c,false),r (c,false))
    · exact Tracks.input _ _ _ ((a,c),true,x (c,true),r (c,true))
  have hs (a : Bool) (F : Tensor K C D) (u : C → D → ℝ)
      (h : Safe (act (z a) (lift φ F)) u) : Safe (act (b a) F) u := by
    intro x hx
    exact h x fun h0 => hx ((ha a F x).eq (Tracks.zero _ _ _) hy h0)
  have hm (a : Bool) (F : Tensor K C D) (u : C → D → ℝ) (x : Word C D) :
      Tracks φ (chart G) y (grade (act (z a) (lift φ F)) u x) (grade (act (b a) F) u x) := by
    rw [grade,grade]
    split
    · exact ha a F x
    exact Tracks.zero _ _ _
  exact ⟨_,⟨b false,w,hs false f w hg,rfl⟩,
    b true,v,hs true h v hq,funext fun x => (hm true h v x).eq (hm false f w x) hy (congrFun e x)⟩


end Packed

end Holant.Channel.Filtration