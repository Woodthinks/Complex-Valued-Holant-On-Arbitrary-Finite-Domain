import Holant.ChannelFlagAmalgam
import Holant.ChannelFlagSpecialize
import Holant.ChannelFlagFunction

/-!
# Orbit separation by polynomial equations

Equality of the two ideals of orbit relations forces a common change
of basis over an extension. The specialization lemma descends this
change to the algebraically closed ground field.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)
open MvPolynomial

def equations (f : Tensor K C D) (p : MvPolynomial (Word C D) K) : Prop :=
  ∀ g, eval (act g f) p = 0

def universal (f : Tensor K C D) : MvPolynomial (Word C D) K →+* Values K C D :=
  eval₂Hom const (coord f)

theorem universal_apply (f : Tensor K C D) (p : MvPolynomial (Word C D) K)
    (g : Group K C D) : universal f p g = eval (act g f) p := by
  change Pi.evalRingHom (fun _ => K) g (eval₂Hom const (coord f) p) = _
  rw [map_eval₂Hom]
  rfl

theorem universal_ker (f : Tensor K C D) (p : MvPolynomial (Word C D) K) :
    p ∈ RingHom.ker (universal f) ↔ equations f p := by
  rw [RingHom.mem_ker]
  exact ⟨fun h g => (universal_apply f p g).symm.trans (congrFun h g),
    fun h => funext fun g => (universal_apply f p g).trans (h g)⟩

variable {f h : Tensor K C D}

theorem orbit_of_equations [IsAlgClosed K] (he : ∀ p, equations f p ↔ equations h p) :
    Orbit f h := by
  have e : RingHom.ker (universal f) = RingHom.ker (universal h) := by
    ext p
    rw [universal_ker,universal_ker,he]
  obtain ⟨L,s,i,j,eq⟩ := Extension.coincidence _ _ e
  have same : i.comp const = j.comp const := by
    ext r
    specialize eq (MvPolynomial.C r)
    simpa only [universal,eval₂Hom_C,RingHom.comp_apply] using eq
  have hi : act (point i) (lift (i.comp const) f) = act (point j) (lift (i.comp const) h) := by
    funext x
    have t := eq (X x)
    simp only [universal,eval₂Hom_X',point_coord] at t
    rwa [← same] at t
  apply specialize_orbit (i.comp const)
  refine ⟨(point j)⁻¹ * point i,?_⟩
  rw [act_mul,hi,← act_mul,inv_mul_cancel,act_one]

theorem separate [IsAlgClosed K] (he : ∀ p, equations f p → equations h p)
    (hn : ¬ Orbit f h) : ∃ p, equations h p ∧ ¬ equations f p := by
  by_contra! h
  exact hn (orbit_of_equations fun p => ⟨he p,h p⟩)


end Packed

end Holant.Channel.Filtration