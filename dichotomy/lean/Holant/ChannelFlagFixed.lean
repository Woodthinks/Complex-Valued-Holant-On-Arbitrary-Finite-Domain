import Holant.ChannelFlagTrace
import Holant.ChannelFlagReach
import Holant.ChannelFlagTwist

/-!
# Fixed points and descent of a strict orbit test

The nearest point to the neutral flag is invariant under all
ground-field automorphisms. An adapted frame over the ground field
can be used by the trace lemma.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers

variable {L : Type} [Field L]

variable {k : Type} [Field k] [Algebra k L] [Algebra L K] [Algebra k K] [IsScalarTower k L K]


omit [Fintype C] [DecidableEq C] in
theorem tower (b : Chart k C D) :
    extend (algebraMap L K) (changeOf (fun c => pushed (algebraMap k L) (b c))) =
      extend (algebraMap k K) (changeOf b) := by
  funext c
  apply Units.ext
  ext i j
  change algebraMap L K ((matrix (pushed (algebraMap k L) (b c))).val i j) =
    algebraMap k K ((matrix (b c)).val i j)
  rw [matrix_pushed]
  exact (IsScalarTower.algebraMap_apply k L K _).symm

variable {n : ℕ} {S : Set (Tensor K C D)} {f : Tensor k C D} {r : ℝ}

variable [Finite k] [Finite L] [FiniteDimensional k L] [Normal k K] [Infinite K]

theorem fixed_test (hs : ∀ σ : L ≃ₐ[k] L, ∀ t ∈ S,
      lift (σ.liftNormal K).toRingEquiv.toRingHom t ∈ S)
    (hf : Closed f) (hr : r < 0)
    (hn : (patch (algebraMap L K) n S (lift (algebraMap k K) f) r).Nonempty) :
    tensor n (lift (algebraMap k K) f) ∈ space n S := by
  obtain ⟨x,hx,hinv⟩ := invariant_point (patch_region _ _ _ _ _) hn
  have h (c : C) (σ : L ≃ₐ[k] L) : twist σ.toRingEquiv (x c) = x c := by
    apply hinv σ.toRingEquiv _ c
    exact patch_stable _ (hs σ) (algebraMap L K) σ.toRingEquiv
      (funext fun _ => (σ.liftNormal K).commutes _) (σ.liftNormal_commutes _) hx
  let y := fun c => restrictFlag (algebraMap k L) (x c)
  choose b hb using fun c => adapted_pair (y c) (y c)
  let d : Chart L C D := fun c => pushed (algebraMap k L) (b c)
  have hd : fitted x d := fun c => descend (h c) (hb c).1
  have ha := (patch_iff hd).mp hx
  have e : extend (algebraMap L K) (changeOf d) = extend (algebraMap k K) (changeOf b) := tower b
  rw [e] at ha
  exact contradicts hf hr ha


end Powers

end Packed

end Holant.Channel.Filtration