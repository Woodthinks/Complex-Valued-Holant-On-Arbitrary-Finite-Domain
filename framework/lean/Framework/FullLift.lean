import Framework.XiaProjection
import Framework.TransposeClassification

/-! The normalized matrices in a full inverse image of projective directions can be recovered after any change of basis. Two embeddings have equal full lifts exactly when the projective lists agree. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Lifts
open Matrix Structure Forms

variable {D : Type} [Fintype D] [DecidableEq D] (S : Systems.Projective D)
variable {A B X Y : Mat D}

def sheet : Set (Mat D) := {X | X ∈ S.val ∧ X.det=1}

theorem sheet_eq : sheet S = (fun A : SL D => A.val) '' (lift S : Set (SL D)) := by
  ext M
  exact ⟨fun ⟨a,e⟩ => ⟨⟨M,e⟩,a,rfl⟩,fun ⟨A,m,t⟩ => t ▸ ⟨m,A.property⟩⟩

theorem unique_det (a : IsUnit A) (e : A*X=Y*A) : X.det=Y.det := by
  have t := congrArg Matrix.det e
  rw [det_mul,det_mul,mul_comm Y.det] at t
  exact ((isUnit_iff_isUnit_det A).mp a).mul_left_cancel t

theorem transported (a : IsUnit A) (Y : Mat D) :
    Y ∈ view A (sheet S) ↔ Y ∈ view A (S.val : Set (Mat D)) ∧ Y.det=1 := by
  constructor
  · rintro ⟨X,⟨m,h⟩,e⟩
    exact ⟨⟨X,m,e⟩,(unique_det a e).symm.trans h⟩
  rintro ⟨⟨X,m,e⟩,h⟩
  exact ⟨X,⟨m,(unique_det a e).trans h⟩,e⟩

theorem rescale (k : X ∈ view A (S.val : Set (Mat D))) (c : ℂ) :
    c • X ∈ view A (S.val : Set (Mat D)) := by
  obtain ⟨M,m,e⟩ := k
  refine ⟨c • M,?_,by rw [Matrix.mul_smul,e,Matrix.smul_mul]⟩
  change c • M ∈ S.val
  rw [← S.property.2]
  exact ⟨M,m,c,rfl⟩

def table (A : Mat D) := scalarOrbit '' view A (sheet S)

theorem det_one (a : IsUnit A) (k : X ∈ view A (sheet S)) : X.det=1 :=
  ((transported S a X).mp k).2

theorem recover (a : IsUnit A) (Y : Mat D) :
    Y ∈ view A (sheet S) ↔ scalarOrbit Y ∈ table S A ∧ Y.det=1 := by
  constructor
  · exact fun k => ⟨⟨Y,k,rfl⟩,det_one S a k⟩
  rintro ⟨⟨X,k,e⟩,h⟩
  obtain ⟨c,_,rfl⟩ := scalarOrbit_eq_iff.mp e
  exact (transported S a _).mpr ⟨rescale S ((transported S a X).mp k).1 c,h⟩

theorem table_eq (a : IsUnit A) (b : IsUnit B) :
    table S A=table S B ↔ view A (sheet S)=view B (sheet S) := by
  constructor
  · intro h
    ext X
    rw [recover S a,recover S b,h]
  exact fun t => by rw [table,table,t]

end Holant.Framework.Lifts
