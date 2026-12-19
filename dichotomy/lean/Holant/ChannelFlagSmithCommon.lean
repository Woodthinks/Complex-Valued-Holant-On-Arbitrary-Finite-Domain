import Holant.ChannelFlagSeparation
import Holant.ChannelFlagSmithPlace
import Holant.ChannelFlagSmithOpposite
import Holant.ChannelFlagSmithSpecialize

/-!
# Common reduction of a tensor and an orbit limit

A polynomial orbit relation over the original field supplies the
kernel inclusion for the integral orbit family. A dominating valuation
ring realizes a generic framed tensor and the given special fibre.
The opposite limits in a common residue extension descend by polynomial
specialization. No discreteness, cocharacter approximation or choice
of a common uniformizer is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open MvPolynomial
variable {A k : Type} [CommRing A] [Field k]
    (u : A →+* K) (v : A →+* k) (X Y : Tensor A C D)

def genericMap : MvPolynomial (Word C D) A →+* Values K C D :=
  (universal (u ∘ X)).comp (MvPolynomial.map u)

def residueMap : MvPolynomial (Word C D) A →+* k :=
  v.comp (eval Y)

theorem relations (h : RingHom.ker u ≤ RingHom.ker v)
    (he : ∀ p, equations (u ∘ X) p → eval (u ∘ Y) p = 0) :
    RingHom.ker (genericMap u X) ≤ RingHom.ker (residueMap v Y) := by
  intro p hp
  apply h
  change u (eval Y p) = 0
  rw [MvPolynomial.map_eval]
  exact he _ ((universal_ker _ _).mp hp)

variable {E : Type} [Field E]
    (i : Values K C D →+* E) (V : ValuationSubring E)
    (t : MvPolynomial (Word C D) A →+* V)

theorem generic_orbit (ht : ∀ p, V.subtype (t p) = i (genericMap u X p)) :
    Orbit (V.subtype ∘ (t ∘ MvPolynomial.C ∘ X)) (V.subtype ∘ (t ∘ MvPolynomial.X)) := by
  have ex : V.subtype ∘ (t ∘ MvPolynomial.C ∘ X) = lift (i.comp const) (u ∘ X) := by
    funext a
    simp only [Function.comp_apply,ht,genericMap,RingHom.comp_apply,map_C,universal,eval₂Hom_C]
    rfl
  refine ⟨point i,?_⟩
  rw [ex]
  funext a
  simp only [Function.comp_apply,ht,genericMap,RingHom.comp_apply,map_X,universal,
    eval₂Hom_X',point_coord]

theorem common_reduction [IsAlgClosed k] (h : RingHom.ker u ≤ RingHom.ker v)
    (he : ∀ p, equations (u ∘ X) p → eval (u ∘ Y) p = 0) :
    ∃ z, Step (v ∘ X) z ∧ Step (v ∘ Y) z := by
  obtain ⟨L,s,i,V,t,F,m,c,j,φ,ht,hφ,hv⟩ := Extension.place _ _ (relations u v X Y h he)
  have ho := generic_orbit u X i V t ht
  obtain ⟨z,h₁,h₂⟩ := Smith.opposite φ hv ho
  have ex : φ ∘ (t ∘ MvPolynomial.C ∘ X) = lift j (v ∘ X) := by
    funext x
    simp only [Function.comp_apply,hφ,residueMap,RingHom.comp_apply,eval_C,lift]
  have ey : φ ∘ (t ∘ MvPolynomial.X) = lift j (v ∘ Y) := by
    funext x
    simp only [Function.comp_apply,hφ,residueMap,RingHom.comp_apply,eval_X,lift]
  rw [ex] at h₁
  rw [ey] at h₂
  exact specialize_common j h₁ h₂

theorem compare_reduction [IsAlgClosed k] (h : RingHom.ker u ≤ RingHom.ker v)
    (he : ∀ p, equations (u ∘ X) p → eval (u ∘ Y) p = 0)
    {Z : Tensor k C D} (hz : Below (v ∘ X) Z) (hc : Closed Z) (hy : Closed (v ∘ Y)) :
    Orbit Z (v ∘ Y) := by
  obtain ⟨z,hx,ht⟩ := common_reduction u v X Y h he
  exact compare (.single hx) (.single ht) hz hc hy


end Packed

end Holant.Channel.Filtration