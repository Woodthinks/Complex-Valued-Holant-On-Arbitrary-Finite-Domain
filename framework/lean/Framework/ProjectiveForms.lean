import Framework.FullLift

/-! The normalizer test classifies projective tables in fixed equality coordinates. A finite table has only finitely many retained laws. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Lifts
open Matrix Structure Forms

variable {D : Type} [Fintype D] [DecidableEq D] (S : Systems.Projective D)
variable {A B : Mat D}

def Stable (A : Mat D) :=
  ∀ X ∈ view A (sheet S), scalarOrbit Xᵀ ∈ table S A

def Related (A B : Mat D) :=
  ∃ O : Mat D, Oᵀ*O=1 ∧ table S (O*A)=table S B

theorem stable_iff (a : IsUnit A) :
    Stable S A ↔ ∀ X ∈ view A (sheet S), Xᵀ ∈ view A (sheet S) := by
  constructor
  · intro h X k
    exact (recover S a _).mpr ⟨h _ k,by rw [det_transpose,det_one S a k]⟩
  exact fun h X k => ⟨_,h X k,rfl⟩

theorem related_iff (a : IsUnit A) (b : IsUnit B) :
    Related S A B ↔ Equivalent (sheet S) A B := by
  unfold Related Equivalent
  apply exists_congr
  intro O
  apply and_congr_right
  intro q
  have o := isUnit_of_mul_isUnit_right (q.symm ▸ isUnit_one : IsUnit (Oᵀ*O))
  rw [table_eq S (o.mul a) b,compose a]

theorem complete (a : IsUnit A) (s : Stable S A) :
    ∃ u : Retained (sheet S), Related S A (model u) := by
  obtain ⟨u,h⟩ := normal_form a ((stable_iff S a).mp s)
  exact ⟨u,(related_iff S a (witness u).1).mpr h⟩

theorem compare (u v : Retained (sheet S)) :
    Related S (model u) (model v) ↔ EquivalentLaw u.val v.val :=
  (related_iff S (witness u).1 (witness v).1).trans (Forms.list u v)

theorem finite_laws [Nonempty D] (p : (Rows.directions S.val).Finite) :
    Finite (Retained (sheet S)) := by
  apply Forms.finite
  rw [sheet_eq]
  exact (finite S p).image _

end Holant.Framework.Lifts
