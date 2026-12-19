import Holant.MachineTerminalJointColumns

/-! Padded zero sectors carry no letters. All nonempty coordinates
in a sector table come from its searched joint frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical
variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x, Field (J x)] {e : Index J}
  {P : ∀ x, Matrix D D (J x)} {Q : ∀ x, I → Matrix (D × D) (D × D) (J x)}

namespace Book

abbrev Active (P : ∀ x,Matrix D D (J x)) := {x // P x ≠ 0}

variable (B : Book d (fun x : Active P => enc x.val) (e.pull Subtype.val)
  (fun x => P x.val) (fun x => Q x.val))

omit [Fintype I] [DecidableEq I] in
theorem active_of_letter (x : X) (i : SectorCarrier (rank (P:=P) x)) : P x ≠ 0 := by
  intro h
  have l : i.1.val < (P x).rank := i.1.isLt
  rw [h,Matrix.rank_zero] at l
  omega

omit [Fintype I] [DecidableEq I] [Fintype D] in
private theorem empty_mul {E K : Type} [Fintype E] [IsEmpty E] [Field K]
    (U : Matrix D E K) (V : Matrix E D K) : U * V = 0 := by
  ext
  rw [Matrix.mul_apply,Fintype.sum_empty]
  rfl

def padded (test : Tests enc (fun x => P x ≠ 0)) : Column enc e P where
  size := rank
  U x := fun a i => B.column.U ⟨x,active_of_letter x i⟩ a i
  V x := fun i a => B.column.V ⟨x,active_of_letter x i⟩ i a
  known := by
    apply Known.cases _ test B.knownRank
    refine (Known.const _ 0).cong ?_
    rintro ⟨x,h⟩
    apply Fin.ext
    change 0 = (P x).rank
    rw [not_not.mp h,Matrix.rank_zero]
  project x := by
    by_cases h : P x ≠ 0
    · exact B.column.project ⟨x,h⟩
    · have z := not_not.mp h
      have : IsEmpty (SectorCarrier (rank (P:=P) x)) := ⟨fun i => active_of_letter x i z⟩
      exact (empty_mul _ _).trans z.symm
  inverse x := by
    ext i j
    exact congrArg (fun m => m i j) (B.column.inverse ⟨x,active_of_letter x i⟩)
  left := by
    intro r a i
    exact (B.column.left r a i).read (fun x : {x // rank (P:=P) x = r} =>
      ⟨⟨x.val,active_of_letter x.val (Equiv.cast (congrArg SectorCarrier x.property.symm) i)⟩,x.property⟩) (.identity _)
  right := by
    intro r i a
    exact (B.column.right r i a).read (fun x : {x // rank (P:=P) x = r} =>
      ⟨⟨x.val,active_of_letter x.val (Equiv.cast (congrArg SectorCarrier x.property.symm) i)⟩,x.property⟩) (.identity _)

variable {R : ∀ x, Fin b → Matrix D D (J x)}
  {T : ∀ x, Fin b → I → Matrix (D × D) (D × D) (J x)}
  (books : ∀ j, Book d (fun x : Active (fun x => R x j) => enc x.val) (e.pull Subtype.val)
    (fun x => R x.val j) (fun x => T x.val j))
  (active : ∀ j,Tests enc (fun x => R x j ≠ 0))

def sectorFrames := JointFrame.sectorFrames (R:=R) (fun j => padded (P:=fun x => R x j) (Q:=fun x => T x j) (e:=e) (books j) (active j))

end Book
end Holant.Oracle.Chart.JointFrame
