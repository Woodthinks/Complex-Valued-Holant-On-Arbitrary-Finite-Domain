import Holant.MachinePairPad
import Holant.MachineRegisterAnchor

/-!
# Reading a pure matching as an alternating pair network

A local matrix has separate column and row alphabets. They need
only be identified with the spins on their respective wires. An
equivalence of ends records all incidence multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Tour
open Matrix ClassicalSum.Cycle Channel.Filtration.Rigid

structure Circle {n : ℕ} (w : Fin n → ℕ) {J : Type} (X Y : J → Type) where
  ports : J × Bool ≃ End n
  src : ∀ i, X i ≃ Fin (w (ports (i,false)).1)
  dst : ∀ i, Y i ≃ Fin (w (ports (i,true)).1)

namespace Circle
variable {n d : ℕ} {w : Fin n → ℕ} {J K : Type} {X Y : J → Type} (C : Circle w X Y)

def pairing : Pairing n where
  join s := C.ports ((C.ports.symm s).1,!(C.ports.symm s).2)
  twice s := by simp
  distinct s := by
    obtain ⟨⟨i,b⟩,rfl⟩ := C.ports.surjective s
    simp

theorem turned (i : J) (b : Bool) :
    C.pairing.join (C.ports (i,b)) = C.ports (i,!b) := by simp [pairing]

def start (s : End n) := (C.ports.symm s).2 = false

instance : DecidablePred C.start := fun _ => inferInstanceAs (Decidable (_ = false))

theorem flip (s : End n) : C.start (C.pairing.join s) ↔ ¬C.start s := by
  obtain ⟨⟨i,b⟩,rfl⟩ := C.ports.surjective s
  simp [start,turned]

def starts : J ≃ {s // C.start s} where
  toFun i := ⟨C.ports (i,false),by simp [start]⟩
  invFun s := (C.ports.symm s.val).1
  left_inv _ := by simp
  right_inv s := Subtype.ext (by
    have h : (C.ports.symm s.val).2 = false := s.property
    change C.ports ((C.ports.symm s.val).1,false) = s.val
    rw [← h]
    exact C.ports.apply_symm_apply s.val)

def input (x : ∀ i, Fin (w i)) (j : J) :=
  (C.src j).symm (x (C.ports (j,false)).1)

def output (x : ∀ i, Fin (w i)) (j : J) :=
  (C.dst j).symm (x (C.ports (j,true)).1)

variable [Field K] (M : Pieces.Matrices K X Y)

def raw (j : J) (a b : ℕ) : K :=
  if ha : a < w (C.ports (j,false)).1 then
    if hb : b < w (C.ports (j,true)).1 then
      M j ((C.dst j).symm ⟨b,hb⟩) ((C.src j).symm ⟨a,ha⟩)
    else 0
  else 0

def arc (s : End n) (a b : ℕ) : K :=
  let j := C.ports.symm s
  if j.2 then C.raw M j.1 b a else C.raw M j.1 a b

theorem reverse (s : End n) (a b : ℕ) :
    C.arc M (C.pairing.join s) a b = C.arc M s b a := by
  obtain ⟨⟨i,e⟩,rfl⟩ := C.ports.surjective s
  cases e <;> simp [turned,arc]

variable [Fintype J]

def value := ∑ x : ∀ i, Fin (w i), ∏ j, M j (C.output x j) (C.input x j)

theorem small : C.value M = C.pairing.small w (C.arc M) C.start := by
  unfold value Pairing.small
  refine Finset.sum_congr rfl fun x _ => ?_
  apply Fintype.prod_equiv C.starts
  intro j
  change _ = C.arc M (C.ports (j,false)) (x (C.ports (j,false)).1).val
    (x (C.pairing.join (C.ports (j,false))).1).val
  rw [turned]
  simp only [arc,Equiv.symm_apply_apply,Bool.false_eq_true,↓reduceIte]
  change _ = C.raw M j (x (C.ports (j,false)).1).val (x (C.ports (j,true)).1).val
  rw [raw,dite_eq_left (x (C.ports (j,false)).1).isLt,dite_eq_left (x (C.ports (j,true)).1).isLt]
  rfl

def walks (d : ℕ) := C.pairing.walks (C.pairing.pad w (C.arc M) d)

theorem result (hw : ∀ i, w i ≤ d) :
    C.value M = Walk.product (C.walks M d) :=
  (C.small M).trans (C.pairing.small_eval w (C.arc M) C.start C.flip hw (C.reverse M))

end Circle
end Holant.Oracle.Tour
