import Holant.PackedFibreExtraction

/-! Reindexing the sector table into solver keys preserves exactly the
nonzero local rows used by the occupied-choice test. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
open Channel.Filtration Oracle Tour
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {D : Type} {d : Data D} {B : Fibre d.K} {A : d.C → Type}
  (L : SectorWiring B A) (o : L.Oriented)
  (G : ∀ v,(∀ i : d.I v,A (Physical.edge d.pin v i)) → d.K)

theorem extract_local_nonzero_iff (v : Fin B.reg.v) :
    (∃ z : (L.extract o G).Key v,
      Rigid.Pieces.head ((L.extract o G).data v) z ≠ 0) ↔ G (L.vertex v) ≠ 0 := by
  constructor
  · rintro ⟨z,live⟩ zero
    apply live
    change G (L.vertex v) ((L.coordinates o v).symm z) = 0
    rw [zero]
    rfl
  · intro live
    have entry : ∃ z,G (L.vertex v) z ≠ 0 := by
      by_contra dead
      apply live
      funext z
      exact not_not.mp (fun nz => dead ⟨z,nz⟩)
    obtain ⟨z,nonzero⟩ := entry
    refine ⟨L.coordinates o v z,?_⟩
    change G (L.vertex v) ((L.coordinates o v).symm (L.coordinates o v z)) ≠ 0
    rwa [Equiv.symm_apply_apply]

theorem extract_occupied_iff :
    (∀ v : Fin (L.extract o G).reg.v,
      ∃ z : (L.extract o G).Key v,Rigid.Pieces.head ((L.extract o G).data v) z ≠ 0) ↔
      ∀ v : d.W,G v ≠ 0 := by
  constructor
  · intro live v
    obtain ⟨j,rfl⟩ := L.vertex.surjective v
    exact (L.extract_local_nonzero_iff o G j).mp (live j)
  · intro live v
    exact (L.extract_local_nonzero_iff o G v).mpr (live (L.vertex v))

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.SectorWiring
