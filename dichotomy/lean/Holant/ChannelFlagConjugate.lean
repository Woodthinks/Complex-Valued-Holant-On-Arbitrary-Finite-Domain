import Holant.ChannelFlagFixed
import Holant.ChannelFlagBad

/-!
# A full Galois orbit of a bad limit

Conjugating a strict one-step degeneration preserves strictness.
A single truncated tensor power separates the given tensor from
the simultaneous orbit span of these conjugates.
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


omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem lift_tower (f : Tensor k C D) :
    lift (algebraMap L K) (lift (algebraMap k L) f) = lift (algebraMap k K) f :=
  funext fun _ => (IsScalarTower.algebraMap_apply k L K _).symm

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem base_fixed (ρ : K ≃ₐ[k] K) (f : Tensor k C D) :
    lift ρ.toRingEquiv.toRingHom (lift (algebraMap k K) f) = lift (algebraMap k K) f :=
  funext fun _ => ρ.commutes _

def conjugate (K : Type) [Field K] [Algebra L K]
    (y : Tensor L C D) (σ : L ≃ₐ[k] L) :=
  lift (algebraMap L K) (lift σ.toRingEquiv.toRingHom y)

variable [Normal k K]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem conj_action (y : Tensor L C D) (σ : L ≃ₐ[k] L) :
    conjugate K y σ =
      lift (σ.liftNormal K).toRingEquiv.toRingHom (lift (algebraMap L K) y) :=
  funext fun _ => (σ.liftNormal_commutes K _).symm

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem conj_mul (y : Tensor L C D) (σ τ : L ≃ₐ[k] L) :
    lift (σ.liftNormal K).toRingEquiv.toRingHom (conjugate K y τ) = conjugate K y (σ*τ) :=
  funext fun _ => σ.liftNormal_commutes K _

theorem strict_conj {f : Tensor k C D} {y : Tensor L C D}
    (e : Step (lift (algebraMap k K) f) (lift (algebraMap L K) y))
    (b : ¬ Orbit (lift (algebraMap k K) f) (lift (algebraMap L K) y))
    (σ : L ≃ₐ[k] L) :
    Step (lift (algebraMap k K) f) (conjugate K y σ) ∧
      ¬ Orbit (lift (algebraMap k K) f) (conjugate K y σ) := by
  rw [conj_action]
  constructor
  · simpa only [base_fixed] using e.lift (σ.liftNormal K).toRingEquiv.toRingHom
  · intro h
    apply b
    have he := h.lift (σ.liftNormal K).symm.toRingEquiv.toRingHom
    rw [base_fixed] at he
    have iden (z : Tensor K C D) : lift (σ.liftNormal K).symm.toRingEquiv.toRingHom
        (lift (σ.liftNormal K).toRingEquiv.toRingHom z) = z :=
      funext fun _ => (σ.liftNormal K).symm_apply_apply _
    rwa [iden] at he

variable [Finite k] [Finite L] [FiniteDimensional k L] [IsAlgClosed K]

theorem finite_test {f : Tensor k C D} (hf : Closed f)
    {g : Group L C D} {w : C → D → ℝ}
    (hs : Safe (act (extend (algebraMap L K) g) (lift (algebraMap k K) f)) w) :
    Orbit (lift (algebraMap k K) f)
      (grade (act (extend (algebraMap L K) g) (lift (algebraMap k K) f)) w) := by
  let y := grade (act g (lift (algebraMap k L) f)) w
  have e : grade (act (extend (algebraMap L K) g) (lift (algebraMap k K) f)) w =
      lift (algebraMap L K) y := by
    rw [← lift_tower (L := L),act_lift,grade_lift]
  rw [e]
  by_contra bad
  have hy : Step (lift (algebraMap k K) f) (lift (algebraMap L K) y) :=
    ⟨_,_,hs,e⟩
  let S := (univ : Finset (L ≃ₐ[k] L)).image (conjugate K y)
  obtain ⟨n,hn⟩ := excludes S (f := lift (algebraMap k K) f) (by
    intro t ht
    obtain ⟨σ,_,rfl⟩ := mem_image.mp ht
    exact strict_conj hy bad σ)
  have hi : grade (act (extend (algebraMap L K) g) (lift (algebraMap k K) f)) w ∈
      (S : Set (Tensor K C D)) := by
    rw [e]
    exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
  obtain ⟨r,hr,ha⟩ := patch_nonempty hs hi n
  apply hn
  refine fixed_test ?_ hf hr ha
  intro σ t ht
  obtain ⟨τ,_,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨σ*τ,mem_univ _, (conj_mul y σ τ).symm⟩


end Powers

end Packed

end Holant.Channel.Filtration