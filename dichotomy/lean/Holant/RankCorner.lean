import Holant.RankFamily
import Holant.RankRect

/-!
# A monoid in image coordinates

Its concrete elements are all compressed ordinary words. Its cone is
the corner of the physical cone, transported back by the two rectangular
coordinate matrices. The coordinate maps need no oracle implementation.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Channel.Register Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {E : Matrix Y X ℂ} {L : Matrix X Y ℂ} {T : Submonoid (Mat Y)}

structure Retraction (T : Submonoid (Mat Y)) (E : Matrix Y X ℂ) (L : Matrix X Y ℂ) : Prop where
  cancel : L * E = 1
  identity : E * L ∈ T
  enc : Entries E
  dec : Entries L

namespace Retraction
variable (r : Retraction T E L)
include r

theorem transform : Transform (fun M : Mat X => E*M*L) :=
  transfer_transform r.cancel r.enc r.dec

def image (r : Retraction T E L) : Submonoid (Mat X) where
  carrier := {M | E*M*L ∈ T}
  one_mem' := by rw [Set.mem_ofPred_eq,Matrix.mul_one]; exact r.identity
  mul_mem' := by
    intro M N hM hN
    change E*(M*N)*L ∈ T
    rw [r.transform.mul M N]
    exact T.mul_mem hM hN

theorem retract (M : Mat X) : L * (E*M*L) * E = M := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.cancel,Matrix.one_mul,Matrix.mul_assoc,
    r.cancel,Matrix.mul_one]

theorem image_eq : Carr r.image = (fun M => L*M*E) '' Carr T := by
  ext M
  constructor
  · intro h
    exact ⟨E*M*L,h,r.retract M⟩
  · rintro ⟨N,hn,rfl⟩
    change E * (L*N*E) * L ∈ T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (E * L * N)]
    exact T.mul_mem (T.mul_mem r.identity hn) r.identity

theorem common (h : Common (Carr T)) : Common (Carr r.image) := by
  rw [r.image_eq]
  exact common_compress h r.enc r.dec

theorem seen_iff (M : Mat X) : Seen r.image M ↔ Seen T (E*M*L) := by
  constructor
  · intro h
    apply cone_mono _ (r.transform.continuous _ _ h)
    rintro _ ⟨_,⟨N,hn,rfl⟩,rfl⟩
    exact seen (R := T) (A := E*N*L) hn
  intro h
  change tab M ∈ cone (tab '' Carr r.image)
  rw [← r.retract M,r.image_eq]
  let S := Carr T
  apply right_cone E _ (left_cone L (T := tab '' ((fun U => L*U) '' S)) ?_ h)
  · rintro _ ⟨_,⟨N,hn,rfl⟩,eq⟩
    rw [← tab_inj eq]
    exact subset_cone _ ⟨_,⟨N,hn,rfl⟩,rfl⟩
  · rintro _ ⟨N,hn,eq⟩
    rw [← tab_inj eq]
    exact subset_cone _ ⟨_,⟨N,hn,rfl⟩,rfl⟩

theorem source {F : Set (Mat Y) → Prop} (s : Source F T) :
    Source (Transport T (fun _ : Unit => fun M : Mat X => E*M*L) F) r.image :=
  ⟨transport_rule (fun _ => r.transform),⟨T,le_rfl,s,fun _ _ h => h⟩,r.common s.field⟩

end Retraction
end Holant.Rank
