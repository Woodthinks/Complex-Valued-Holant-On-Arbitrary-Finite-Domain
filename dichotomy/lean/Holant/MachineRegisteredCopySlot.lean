import Holant.MachineRegisteredSupportedCopy
import Holant.MachineWeylSpecialization

/-! A readable physical copy tensor can be split and then compressed
through the very same searched slot frame, producing dense line reads. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Chart.Cut
open Matrix Oracle.Book
open scoped Classical

variable {H A I K : Type} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [Fintype I] [Field K] (U : Matrix H A K) (V : Matrix A H K)

omit [DecidableEq H] [Fintype I] in
theorem embed (inverse : V * U = 1) {Q : I → Matrix A A K} (cut : Cut Q) :
    Cut (fun i => U * Q i * V) := by
  exact embed_supported U V cut (fun i => by rw [inverse,Matrix.one_mul])
    (fun i => by rw [inverse,Matrix.mul_one])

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
  (inverse : ∀ x,right x * left x = 1)
  {physical : ∀ x,J x → Matrix A A (Ω x)} (cut : ∀ x,Cut (physical x))
  (copyEq : ∀ x,(algebraMap (F x) (Ω x)).mapMatrix (copy x) =
    Cut.copy (fun i => (left x).map (θ x).toRingHom * physical x i * (right x).map (θ x).toRingHom))

def slotLine (P : ∀ x,Fin m → Matrix H H (L x)) (x : X)
    (i : Fin (denseLabels P x).length) : Matrix A A (L x) :=
  right x * P x (denseSelect P x i) * left x

include extension readLeft readRight in
omit [DecidableEq H] [Fintype A] [DecidableEq A] [(x : X) → Fintype (F x)] [(x : X) → Fintype (L x)] in
theorem slotLine_read {P : ∀ x,Fin m → Matrix H H (L x)}
    (read : ∀ i,MatRead enc g (fun x => P x i))
    {Y : Type} {source : Y → Word} (r : Y → X)
    (i : ∀ y,Fin (denseLabels P (r y)).length)
    (hr : Computes source (fun y => enc (r y))) (hi : Counts source (fun y => (i y).val)) :
    MatRead source (g.pull r) (fun y => slotLine left right P (r y) (i y)) := by
  exact supportedSlotLine_read extension left right readLeft readRight read r i hr hi

include extension size degree readCopy inverse cut copyEq in
/-- Once a unified copy tensor is readable, both the machine's line
reader and its one-to-one matching with the actual physical packet are
constructed by finite search. -/
theorem recover_slot_lines :
    ∃ P : ∀ x,Fin m → Matrix H H (L x),
      (∀ i,MatRead enc g (fun x => P x i)) ∧
      Tape enc (fun _ => Tape.array (Tape.number (n := m))) (denseLabels P) ∧
      ∀ x,∃ names : Fin (denseLabels P x).length ≃ J x,
        (∀ i,(θ x).toRingHom.mapMatrix (slotLine left right P x i) = physical x (names i)) ∧
        Cut (slotLine left right P x) := by
  have mapped (x : X) :
      (right x).map (θ x).toRingHom * (left x).map (θ x).toRingHom = 1 := by
    rw [← Matrix.map_mul,inverse]
    exact map_one (θ x).toRingHom.mapMatrix
  exact recover_supported_slot_lines extension θ size degree readCopy left right cut
    (fun x i => by rw [mapped,Matrix.one_mul]) (fun x i => by rw [mapped,Matrix.mul_one]) copyEq

include extension size degree readCopy inverse cut copyEq in
/-- The same searched lines inherit the actual physical Weyl packet,
so its finite solver certificate uses these exact dense names. -/
theorem recover_slot_packet {w : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (square : B × B ≃ A)
    (applicable : ∀ x,Oracle.Chart.Weyl.Applicable w
      (fun i => (physical x i).submatrix square square)) :
    ∃ P : ∀ x,Fin m → Matrix H H (L x),
      (∀ i,MatRead enc g (fun x => P x i)) ∧
      Tape enc (fun _ => Tape.array (Tape.number (n := m))) (denseLabels P) ∧
      ∀ x,∃ names : Fin (denseLabels P x).length ≃ J x,
        (∀ i,(θ x).toRingHom.mapMatrix (slotLine left right P x i) = physical x (names i)) ∧
        Cut (slotLine left right P x) ∧
        Oracle.Chart.Weyl.Applicable w
          (fun i => ((θ x).toRingHom.mapMatrix (slotLine left right P x i)).submatrix square square) := by
  obtain ⟨P,read,labels,packet⟩ := recover_slot_lines extension θ size degree readCopy left right
    inverse cut copyEq
  refine ⟨P,read,labels,?_⟩
  intro x
  obtain ⟨names,eq,hcut⟩ := packet x
  refine ⟨names,eq,hcut,?_⟩
  apply (applicable x).cover
  intro j
  refine ⟨names.symm j,?_⟩
  rw [eq,Equiv.apply_symm_apply]
end Holant.Oracle.Chart.Cut
