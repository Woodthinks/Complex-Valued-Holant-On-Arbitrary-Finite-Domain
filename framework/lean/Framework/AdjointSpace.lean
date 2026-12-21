import Framework.FormOrbits
import Framework.DeterminantTest

/-! Realizing a candidate permutation of a matrix list as its transpose law. Symmetry and the intertwining equations cut out a single linear space. -/
set_option autoImplicit false
set_option maxHeartbeats 848000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {L : Set (Mat D)}
variable {A : Mat D} (f : Equiv.Perm L)

def forms : Submodule ℂ (Mat D) where
  carrier := {C | Cᵀ=C ∧ ∀ X : L, X.valᵀ*C=C*(f X).val}
  zero_mem' := ⟨transpose_zero,fun X => by rw [Matrix.mul_zero,Matrix.zero_mul]⟩
  add_mem' := by
    rintro B C ⟨b,h⟩ ⟨c,k⟩
    exact ⟨by rw [transpose_add,b,c],fun X => by rw [Matrix.mul_add,Matrix.add_mul,h X,k X]⟩
  smul_mem' := by
    rintro z C ⟨c,p⟩
    exact ⟨by rw [transpose_smul,c],fun X => by rw [Matrix.mul_smul,Matrix.smul_mul,p X]⟩

def Realizes (A : Mat D) := IsUnit A ∧ ∀ X : L, adj (gram A) X.val=(f X).val

theorem realizable : polynomial (forms f)≠0 ↔ ∃ A : Mat D, Realizes f A := by
  rw [test]
  constructor
  · rintro ⟨C,⟨s,t⟩,u⟩
    have h : Metric C := ⟨s,u⟩
    obtain ⟨A,a,e⟩ := h.realize
    exact ⟨A,a,fun X => by rw [e]; exact h.equation.mpr (t X)⟩
  rintro ⟨A,u,e⟩
  exact ⟨gram A,⟨(basis u).symm,fun X => (basis u).equation.mp (e X)⟩,(basis u).unit⟩

theorem law_of_stable (u : IsUnit A) (p : ∀ Y ∈ view A L, Yᵀ ∈ view A L) :
    ∃ f : Equiv.Perm L, Realizes f A := by
  have k := (transpose_stable u).mp p
  let g : L → L := fun X => ⟨_,k X.val X.property⟩
  have h : Function.Involutive g := fun X => Subtype.ext ((basis u).twice X)
  exact ⟨h.toPerm g,u,fun _ => rfl⟩

variable {f}
namespace Realizes

theorem stable (a : Realizes f A) : ∀ Y ∈ view A L, Yᵀ ∈ view A L := by
  apply (transpose_stable a.1).mpr
  intro X x
  rw [a.2 ⟨X,x⟩]
  exact (f _).property

theorem twice (a : Realizes f A) : Function.Involutive f := by
  intro X
  apply Subtype.ext
  rw [← a.2,← a.2,(basis a.1).twice]

theorem anti (a : Realizes f A) (X Y : L) (h : X.val*Y.val ∈ L) :
    (f ⟨X.val*Y.val,h⟩).val=(f Y).val*(f X).val := by
  rw [← a.2,← a.2,← a.2]
  exact (basis a.1).reverse _ _

theorem fixes (a : Realizes f A) (c : ℂ) (h : c • (1 : Mat D) ∈ L) :
    f ⟨c • (1 : Mat D),h⟩=⟨c • 1,h⟩ := by
  apply Subtype.ext
  rw [← a.2]
  exact (basis a.1).scalar _

end Realizes

end Holant.Framework.Forms
