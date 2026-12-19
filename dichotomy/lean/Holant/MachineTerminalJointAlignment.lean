import Holant.MachineTerminalJointSectors
import Holant.MachineTerminalJointRoutes

/-! The same simultaneous search supplies the coefficient reader and the
slot reader. A zero head sector is never submitted to the search. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical
variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b n : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x, Field (J x)] {e : Index J}
  {P : ∀ x, Fin b → Matrix D D (J x)} {Q : ∀ x, Fin b → I → Matrix (D × D) (D × D) (J x)}

structure Aligned (d : ℕ) (enc : X → Oracle.Word) (e : Index J)
    (P : ∀ x, Fin b → Matrix D D (J x))
    (Q : ∀ x, Fin b → I → Matrix (D × D) (D × D) (J x)) where
  active : ∀ j, Tests enc (fun x => P x j ≠ 0)
  books : ∀ j, Book d (fun x : Book.Active (fun x => P x j) => enc x.val) (e.pull Subtype.val)
    (fun x => P x.val j) (fun x => Q x.val j)

namespace Aligned

variable (A : Aligned d enc e P Q)
def sectors : SectorFrames enc e P :=
  Book.sectorFrames (R:=P) (T:=Q) (e:=e) A.books A.active

theorem coordinates (j : Fin b) (x : Book.Active (fun x => P x j)) :
    ∃ a : SectorCarrier (A.sectors.size x.val j) ≃ ShapeWord ((A.books j).shape x),
    A.sectors.U x.val j = ((A.books j).U x).submatrix id a ∧
    A.sectors.V x.val j = ((A.books j).V x).submatrix a id :=
  ⟨(A.books j).letters x,rfl,rfl⟩

theorem recover (ops : e.RingOps false (fun _ => True) enc)
    (hp : ∀ j, MatRead enc e (fun x => P x j))
    (hq : ∀ j i, MatRead enc e (fun x => Q x j i))
    (live : ∀ x j, P x j ≠ 0 → ∃ s, Supported d (J x) (P x j) (Q x j) s) :
    Nonempty (Aligned d enc e P Q) := by
  have active := fun j => ((hp j).eq (MatRead.zero ops D D)).not
  refine ⟨⟨active,fun j => Classical.choice ?_⟩⟩
  let r : Book.Active (fun x => P x j) → X := Subtype.val
  exact search (ops.read r (.identity _)) ((hp j).read r (.identity _))
    (fun i => (hq j i).read r (.identity _)) (fun x => live x.val j x.property)

variable [∀ x,Fintype (J x)] {Ω R : X → Type} [∀ x,Field (Ω x)] [∀ x,Field (R x)]
  [∀ x,Algebra (J x) (Ω x)] [∀ x,Algebra (J x) (R x)] [∀ x,Fintype (R x)] {f : Index R}

theorem recover_extension (hs : SufficientShapes D J Ω I d n)
    (ext : Extension.Indexed enc e f) (degree : ∀ x, n ∣ Module.finrank (J x) (R x))
    (hp : ∀ j, MatRead enc e (fun x => P x j))
    (hq : ∀ j i, MatRead enc e (fun x => Q x j i))
    (live : ∀ x j, P x j ≠ 0 → ∃ s, Supported d (Ω x) ((P x j).map (algebraMap (J x) (Ω x)))
      (fun i => (Q x j i).map (algebraMap (J x) (Ω x))) s) :
    Nonempty (Aligned d enc f (fun x j => (P x j).map (algebraMap (J x) (R x)))
      (fun x j i => (Q x j i).map (algebraMap (J x) (R x)))) := by
  refine recover ext.field (fun j a c => ext.embed id _ (.identity _) (hp j a c))
    (fun j i a c => ext.embed id _ (.identity _) (hq j i a c)) ?_
  intro x j h
  obtain ⟨s,g⟩ := live x j (by
    intro z
    apply h
    rw [z]
    ext
    simp)
  exact ⟨s,descend_shape (P:=fun x => P x j) (Q:=fun x => Q x j) s (hs s) degree x g⟩

end Aligned
end Holant.Oracle.Chart.JointFrame
