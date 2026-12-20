import Holant.MachineTerminalSelectedRouteSlot
import Holant.MachineTerminalJointWordRead
import Holant.MachineRelayPad

/-! Compress each measured line to a slot of the selected joint frame.
The reader works on the fixed ambient width while its output retains
the exact slot carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d : ℕ} (s : Shape I d) (i : I) {K : Type} [Field K]

def shapePacket (U : Matrix D (ShapeWord s) K) (V : Matrix (ShapeWord s) D K)
    (Q : Matrix (D × D) (D × D) K) :
    Matrix (ShapeLetter s i × ShapeLetter s i) (ShapeLetter s i × ShapeLetter s i) K :=
  (slotReadback (A := ShapeLetter s) (K := K) i * stack V U) * Q *
    (stack U V * slotEmbedding (A := ShapeLetter s) (K := K) i)

omit [Fintype I] [DecidableEq I] in
theorem shapePacket_width [NeZero d] : Fintype.card (ShapeLetter s i) ≤ d := by
  rw [Fintype.card_fin]
  exact max_le (NeZero.pos d) (Nat.le_of_lt_succ (s i).isLt)

section
variable {X : Type} {enc : X → Oracle.Word} {L : X → Type} [∀ x,Field (L x)]
  {e : Index L} (ops : e.RingOps false (fun _ => True) enc)

include ops in
private theorem readStack {B C : Type} [Fintype B] [Fintype C]
    {U : ∀ x,Matrix B C (L x)} {V : ∀ x,Matrix C B (L x)}
    (left : MatRead enc e U) (right : MatRead enc e V) :
    MatRead enc e (fun x => stack (U x) (V x)) :=
  fun u v => ops.mul (left u.1 v.1) (right v.2 u.2)

include ops in
private theorem readPack {B : Type} [Fintype B] (width : Fintype.card B ≤ d)
    {Q : ∀ x,Matrix (B × B) (B × B) (L x)} (read : MatRead enc e Q) :
    MatRead enc e (fun x => Propagation.pack width (Q x)) := by
  intro u v
  by_cases h : u.1.val < Fintype.card B ∧ u.2.val < Fintype.card B ∧
      v.1.val < Fintype.card B ∧ v.2.val < Fintype.card B
  · simp only [Propagation.pack_apply,Propagation.embed,Matrix.of_apply,dite_eq_left h]
    exact read _ _
  · simp only [Propagation.pack_apply,Propagation.embed,Matrix.of_apply,dite_eq_right h]
    exact ops.zero

include ops in
theorem shapePacket_read [NeZero d]
    {U : ∀ x,Matrix D (ShapeWord s) (L x)} {V : ∀ x,Matrix (ShapeWord s) D (L x)}
    {Q : ∀ x,Matrix (D × D) (D × D) (L x)}
    (left : MatRead enc e U) (right : MatRead enc e V) (read : MatRead enc e Q) :
    MatRead enc e (fun x => Propagation.pack (shapePacket_width s i)
      (shapePacket s i (U x) (V x) (Q x))) := by
  have back := MatRead.mul ops (slot_readback_read (A := ShapeLetter s) ops i)
    (readStack ops right left)
  have front := MatRead.mul ops (readStack ops left right)
    (slot_embedding_read (A := ShapeLetter s) ops i)
  exact readPack ops (shapePacket_width s i) (MatRead.mul ops (MatRead.mul ops back read) front)
end

namespace Aligned
variable {X Y : Type} {b : ℕ} [NeZero d] {enc : X → Oracle.Word} {code : Y → Oracle.Word}
  {L : X → Type} [∀ x,Field (L x)] {e : Index L}
  {P : ∀ x,Fin b → Matrix D D (L x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (L x)}
  (A : Aligned d enc e P Q)

def selectedPacket (x : X) (j : Fin b) (live : P x j ≠ 0) (t : I)
    (M : Matrix (D × D) (D × D) (L x)) :=
  shapePacket (A.selectedShape x j live) t ((A.books j).U ⟨x,live⟩) ((A.books j).V ⟨x,live⟩) M

theorem selectedPacket_read (ops : e.RingOps false (fun _ => True) enc)
    (r : Y → X) (j : Y → Fin b) (live : ∀ y,P (r y) (j y) ≠ 0) (t : Y → I)
    {M : ∀ y,Matrix (D × D) (D × D) (L (r y))}
    (hr : Computes code (fun y => enc (r y))) (hj : Tests code j) (ht : Tests code t)
    (read : MatRead code (e.pull r) M) :
    MatRead code (e.pull r) (fun y => Propagation.pack
      (shapePacket_width (A.selectedShape (r y) (j y) (live y)) (t y))
      (A.selectedPacket (r y) (j y) (live y) (t y) (M y))) := by
  have shapes := A.read_selectedShape r j live hr (hj.number Fin.val)
  intro u v
  apply (shapes.map₂ ht Prod.mk).casesOn
  rintro ⟨s₀,i₀⟩
  let Z := {y // (A.selectedShape (r y) (j y) (live y),t y) = (s₀,i₀)}
  let fromZ : Z → Y := Subtype.val
  have base := hr.read fromZ (.identity _)
  have same (z : Z) : (A.books (j z.val)).shape ⟨r z.val,live z.val⟩ = s₀ :=
    (Prod.mk.inj z.property).1
  obtain ⟨left,right⟩ := A.selectedFrame_read (r ∘ fromZ) (j ∘ fromZ) (fun z => live z.val)
    s₀ same base (hj.read fromZ (.identity _))
  refine (shapePacket_read s₀ i₀ (ops.read _ base) left right (read.read fromZ (.identity _)) u v).cong ?_
  rintro ⟨y,eq⟩
  change (A.selectedShape (r y) (j y) (live y),t y) = (s₀,i₀) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

end Aligned
end Holant.Oracle.Chart.JointFrame
