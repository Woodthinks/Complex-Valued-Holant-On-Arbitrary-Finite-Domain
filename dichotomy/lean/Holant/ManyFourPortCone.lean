import Holant.ManyFourPortClosure
import Holant.BouquetScaling

/-! The algebraic closure obligation for transferring a four-port violation
from a packed representative to the original alphabet. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    {G : Instance F} {B : Bundle (Color G)} {U : Op (Color G) D}

/-- Every paired four-port output of the cone at a whole-graph representative
lies in the polynomial hull of the passing bouquets when the alphabet passes. -/
theorem openCone_orderedFour_hull (hF : Directed.Passes F)
    (hu : U ∈ closure (orbit (network G))) {M : Gate B D}
    (hM : OpenCone (start U) B M) (e : (Σ c, B.port c) ≃ Bool) :
    orderedFour e M ∈ hull {T : Four D | Directed.PassesBase T} := by
  let f := fun v : State B D × State B D → ℂ => orderedFour e (mat v)
  change f (tab M) ∈ hull _
  apply hull_substitution (f := f) (fun p => Regular.var _) _ hM
  rintro _ ⟨a,_,⟨N,hN,rfl⟩,rfl⟩
  exact subset_hull _ ((shape_orderedFour_passes hF hu hN e).smul a)

/-- Algebraic closedness of the bouquet passing set transfers the ordinary
criterion from the source alphabet to paired four-port outputs of its cone. -/
theorem openCone_orderedFour_passes
    (closed : hull {T : Four D | Directed.PassesBase T} = {T | Directed.PassesBase T})
    (hF : Directed.Passes F) (hu : U ∈ closure (orbit (network G))) {M : Gate B D}
    (hM : OpenCone (start U) B M) (e : (Σ c, B.port c) ≃ Bool) :
    Directed.PassesBase (orderedFour e M) := by
  have h := openCone_orderedFour_hull hF hu hM e
  rwa [closed] at h

theorem fails_of_reflected_openCone
    (closed : hull {T : Four D | Directed.PassesBase T} = {T | Directed.PassesBase T})
    (hu : U ∈ closure (orbit (network G))) {M : Gate B D}
    (hM : OpenCone (start U) B M) (e : (Σ c, B.port c) ≃ Bool)
    (hr : Directed.Reflected (orderedFour e M))
    (hf : ¬ Marginal.Pass (Marginal.split (orderedFour e M))) : ¬ Directed.Passes F := by
  intro hF
  have hn : orderedFour e M ≠ 0 := by
    intro h
    apply hf
    intro x y z w
    simp [h,Marginal.split,Marginal.lhs,Marginal.rhs,Marginal.joint]
  exact Directed.base_failure (Directed.reflected_balanced hr) hn hf
    (openCone_orderedFour_passes closed hF hu hM e)

end Holant.Many
