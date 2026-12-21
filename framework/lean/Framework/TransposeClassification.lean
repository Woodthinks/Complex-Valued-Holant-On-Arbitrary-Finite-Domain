import Framework.NormalizerTest

/-! Classification by transpose laws for a fixed finite matrix list. The two determinant tests select the laws and the identifications under the normalizer. -/
set_option autoImplicit false
set_option maxHeartbeats 842000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {L : Set (Mat D)} {A B : Mat D}
variable {f g : Equiv.Perm L}

def EquivalentLaw (f g : Equiv.Perm L) :=
  ∃ p : Equiv.Perm L, polynomial (normalizer p)≠0 ∧ ∀ X, p (f X)=g (p X)

theorem classify (a : Realizes f A) (b : Realizes g B) :
    Equivalent L A B ↔ EquivalentLaw f g := by
  rw [orbits a.1 b.1]
  constructor
  · rintro ⟨N,n,t⟩
    obtain ⟨p,m⟩ := permutation n
    have k := acts n.unit m
    refine ⟨p,(test _).mpr ⟨_,m,n.unit⟩,fun X => ?_⟩
    apply Subtype.ext
    have w := t X X.property
    rw [k,b.2,a.2,k] at w
    exact w.symm
  rintro ⟨p,h,k⟩
  obtain ⟨N,n,w⟩ := (admissible p).mp h
  refine ⟨N,n,fun X x => ?_⟩
  have t := w ⟨X,x⟩
  rw [show conjugate N X=_ from t,b.2,a.2 ⟨X,x⟩,w,k]

abbrev Retained (L : Set (Mat D)) := {f : Equiv.Perm L // polynomial (forms f)≠0}

def model (u : Retained L) : Mat D :=
  Classical.choose ((realizable u.val).mp u.property)

theorem witness (u : Retained L) : Realizes u.val (model u) :=
  Classical.choose_spec ((realizable u.val).mp u.property)

theorem normal_form (a : IsUnit A) (s : ∀ X ∈ view A L, Xᵀ ∈ view A L) :
    ∃ u : Retained L, Equivalent L A (model u) := by
  obtain ⟨f,h⟩ := law_of_stable a s
  let u : Retained L := ⟨f,(realizable f).mpr ⟨A,h⟩⟩
  refine ⟨u,(classify h (witness u)).mpr ⟨Equiv.refl _,?_,fun _ => rfl⟩⟩
  exact (test _).mpr ⟨1,fun X => by rw [Matrix.one_mul,Matrix.mul_one];rfl,isUnit_one⟩

theorem list (u v : Retained L) :
    Equivalent L (model u) (model v) ↔ EquivalentLaw u.val v.val :=
  classify (witness u) (witness v)

theorem finite (s : L.Finite) : Finite (Retained L) := by
  classical
  let _ := s.fintype
  exact inferInstance

end Holant.Framework.Forms
