import Holant.MachineRegisteredCopyRecover

/-! Recover a packet in a common padded carrier.  The rectangular
frame need only be inverse on the support of the physical lines; this
allows the actual registered degree to vary below the fixed width. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Chart.Cut
open Matrix Oracle.Book
open scoped Classical

variable {H A I K : Type} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [Fintype I] [Field K] (U : Matrix H A K) (V : Matrix A H K)

omit [DecidableEq H] [DecidableEq A] [Fintype I] in
theorem embed_supported {Q : I → Matrix A A K} (cut : Cut Q)
    (left : ∀ i,(V * U) * Q i = Q i)
    (right : ∀ i,Q i * (V * U) = Q i) :
    Cut (fun i => U * Q i * V) := by
  constructor
  · intro i
    calc
      (U * Q i * V) * (U * Q i * V) = U * (Q i * (V * U) * Q i) * V := by
        simp only [Matrix.mul_assoc]
      _ = U * Q i * V := by rw [right,cut.idem]
  · intro i j ne
    calc
      (U * Q i * V) * (U * Q j * V) = U * (Q i * (V * U) * Q j) * V := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [right,cut.orth i j ne,Matrix.mul_zero,Matrix.zero_mul]
  · intro i zero
    apply cut.live i
    have h := congrArg (fun M => V * M * U) zero
    have eq : V * (U * Q i * V) * U = Q i := by
      calc
        _ = ((V * U) * Q i) * (V * U) := by simp only [Matrix.mul_assoc]
        _ = Q i := by rw [left,right]
    rw [eq,Matrix.mul_zero,Matrix.zero_mul] at h
    exact h

variable {X : Type} {enc : X → Word} {F L Ω : X → Type}
  [∀ x,Field (F x)] [∀ x,Fintype (F x)] [∀ x,Field (L x)] [∀ x,Fintype (L x)]
  [∀ x,Algebra (F x) (L x)] [∀ x,Field (Ω x)] [∀ x,Algebra (F x) (Ω x)]
  {e : Index F} {g : Index L} {m : ℕ}
  (extension : Extension.Indexed enc e g) (θ : ∀ x,L x →ₐ[F x] Ω x)
  {J : X → Type} [∀ x,Fintype (J x)]
  (size : ∀ x,Fintype.card (J x) ≤ m)
  (degree : ∀ x,m.factorial ∣ Module.finrank (F x) (L x))
  {copy : ∀ x,Matrix (H × H) (H × H) (F x)} (readCopy : MatRead enc e copy)
  (left : ∀ x,Matrix H A (L x)) (right : ∀ x,Matrix A H (L x))
  (readLeft : MatRead enc g left) (readRight : MatRead enc g right)
  {physical : ∀ x,J x → Matrix A A (Ω x)} (cut : ∀ x,Cut (physical x))
  (onLeft : ∀ x i,((right x).map (θ x).toRingHom * (left x).map (θ x).toRingHom) *
    physical x i = physical x i)
  (onRight : ∀ x i,physical x i *
    ((right x).map (θ x).toRingHom * (left x).map (θ x).toRingHom) = physical x i)
  (copyEq : ∀ x,(algebraMap (F x) (Ω x)).mapMatrix (copy x) =
    Cut.copy (fun i => (left x).map (θ x).toRingHom * physical x i * (right x).map (θ x).toRingHom))

def supportedSlotLine (P : ∀ x,Fin m → Matrix H H (L x)) (x : X)
    (i : Fin (denseLabels P x).length) : Matrix A A (L x) :=
  right x * P x (denseSelect P x i) * left x

omit [DecidableEq H] [Fintype A] [DecidableEq A] [∀ x,Fintype (F x)] [∀ x,Fintype (L x)] in
include extension readLeft readRight in
theorem supportedSlotLine_read {P : ∀ x,Fin m → Matrix H H (L x)}
    (read : ∀ i,MatRead enc g (fun x => P x i))
    {Y : Type} {source : Y → Word} (r : Y → X)
    (i : ∀ y,Fin (denseLabels P (r y)).length)
    (hr : Computes source (fun y => enc (r y))) (hi : Counts source (fun y => (i y).val)) :
    MatRead source (g.pull r) (fun y => supportedSlotLine left right P (r y) (i y)) := by
  have labels := (denseLabels_read extension.field P read).read r hr
  have selected := (labels.getIndex hi).finite
  have lookup : MatRead source (g.pull r) (fun y => P (r y) (denseSelect P (r y) (i y))) := by
    intro a b
    by_cases hm : m = 0
    · exact (extension.field.zero.read r hr).cong fun y =>
        ((denseSelect P (r y) (i y)).isLt.not_ge (hm.le.trans (Nat.zero_le _))).elim
    let _ : NeZero m := ⟨hm⟩
    apply Index.Item.selectKnown (fun y => denseSelect P (r y) (i y))
      (fun y j => P (r y) j a b) (Unary.asFin selected)
    intro j
    exact (read j a b).read r hr
  exact MatRead.mul (extension.field.read r hr)
    (MatRead.mul (extension.field.read r hr) (readRight.read r hr) lookup) (readLeft.read r hr)

include extension size degree readCopy cut onLeft onRight copyEq in
theorem recover_supported_slot_lines :
    ∃ P : ∀ x,Fin m → Matrix H H (L x),
      (∀ i,MatRead enc g (fun x => P x i)) ∧
      Tape enc (fun _ => Tape.array (Tape.number (n := m))) (denseLabels P) ∧
      ∀ x,∃ names : Fin (denseLabels P x).length ≃ J x,
        (∀ i,(θ x).toRingHom.mapMatrix (supportedSlotLine left right P x i) = physical x (names i)) ∧
        Cut (supportedSlotLine left right P x) := by
  have ambientCut (x : X) : Cut (fun i => (left x).map (θ x).toRingHom *
      physical x i * (right x).map (θ x).toRingHom) :=
    embed_supported _ _ (cut x) (onLeft x) (onRight x)
  obtain ⟨P,hP,hlabels,actual⟩ := recover_dense_copy extension θ size degree readCopy ambientCut copyEq
  refine ⟨P,hP,hlabels,?_⟩
  intro x
  obtain ⟨names,eq⟩ := actual x
  have matched (i : Fin (denseLabels P x).length) :
      (θ x).toRingHom.mapMatrix (supportedSlotLine left right P x i) = physical x (names i) := by
    have middle := eq i
    change (P x (denseSelect P x i)).map (θ x).toRingHom = _ at middle
    change (right x * P x (denseSelect P x i) * left x).map (θ x).toRingHom = _
    rw [Matrix.map_mul,Matrix.map_mul,middle]
    calc
      _ = (((right x).map (θ x).toRingHom * (left x).map (θ x).toRingHom) *
        physical x (names i)) * ((right x).map (θ x).toRingHom * (left x).map (θ x).toRingHom) := by
          simp only [Matrix.mul_assoc]
      _ = physical x (names i) := by rw [onLeft,onRight]
  refine ⟨names,matched,?_⟩
  apply Cut.reflected (θ x).toRingHom
  have image : (fun i => (θ x).toRingHom.mapMatrix (supportedSlotLine left right P x i)) =
      fun i => physical x (names i) := funext matched
  rw [image]
  exact ⟨fun i => (cut x).idem _,fun i j h => (cut x).orth _ _ (names.injective.ne h),
    fun i => (cut x).live _⟩

end Holant.Oracle.Chart.Cut
