import Holant.DescentSeparation
import Holant.ChannelFlagGeometric
import Holant.ChannelFlagSpecialize
import Holant.ChannelFlagBad

/-!
# Closed packed orbits over arbitrary algebraically closed extensions

A proper limit supplies a separating polynomial. Specialize its
coefficients together with the change of frame, keeping the evaluation
at the original tensor invertible. A return over the smaller field
contradicts the specialized separating equation.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Packed
open Physical (Group)
open Extension Finset
open scoped Classical
variable {K L C D : Type} [Field K] [Field L] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D]

theorem Closed.enlarge [IsAlgClosed K] [IsAlgClosed L] {f : Tensor K C D}
    (hf : Closed f) (φ : K →+* L) : Closed (lift φ f) := by
  intro g w h
  by_contra hn
  have hg : Step (lift φ f) (grade (act g (lift φ f)) w) := ⟨g,w,h,rfl⟩
  obtain ⟨p,hp,hne⟩ := Powers.witness hg hn
  obtain ⟨I,x,y,b,c,hy,hx,hc,hread⟩ :=
    specialize_separating φ (chart g) p (f := f) hne
  have hb := hy.restrict hx
  let u : Group K C D := fun a => ⟨under b a false,under b a true,
    invert_of_good φ g hb a false,invert_of_good φ g hb a true⟩
  have hm (i : Word C D) :
      Tracks φ x y (act g (lift φ f) i) (act u f i) := by
    refine Tracks.sum univ fun j => Tracks.mul ?_ (Tracks.constant _ _ _ (f j))
    refine Tracks.prod univ fun a => ?_
    rcases a with ⟨a,_|_⟩
    · exact hx (a,false,i (a,false),j (a,false))
    exact hx (a,true,i (a,true),j (a,true))
  have hu : Safe (act u f) w := fun i hi =>
    h i fun he => hi ((hm i).eq (Tracks.zero _ _ _) hy he)
  obtain ⟨r,hr⟩ := (hf u w hu).symm
  have hl (i : Word C D) :
      Tracks φ x y (grade (act g (lift φ f)) w i) (grade (act u f) w i) := by
    rw [grade,grade]
    split
    · exact hm i
    exact Tracks.zero _ _ _
  have hv (i : Word C D) :
      Tracks φ x y (act (extend φ r) (grade (act g (lift φ f)) w) i) (f i) := by
    have ht : Tracks φ x y (act (extend φ r) (grade (act g (lift φ f)) w) i)
        (act r (grade (act u f) w) i) := by
      refine Tracks.sum univ fun j => Tracks.mul ?_ (hl j)
      rw [kernel_extend]
      exact Tracks.constant _ _ _ _
    rw [hr] at ht
    exact ht
  exact hread ((readPoly_tracks p hc hv).eq (Tracks.zero _ _ _) hy (hp (extend φ r)))

variable {k : Type} [Field k] [Finite k]

theorem Closed.residue [IsAlgClosed L] {f : Tensor k C D} (hf : Closed f)
    (j : k →+* L) : Closed (lift j f) := by
  let _ := j.toAlgebra
  let i := IsAlgClosed.lift (R := k) (S := AlgebraicClosure k) (M := L)
  have h : Closed (lift (algebraMap k (AlgebraicClosure k)) f) := hf.geometric
  have he : lift j f = lift i.toRingHom (lift (algebraMap k (AlgebraicClosure k)) f) :=
    funext fun x => (i.commutes (f x)).symm
  rw [he]
  exact h.enlarge _

end Holant.Channel.Filtration.Packed
