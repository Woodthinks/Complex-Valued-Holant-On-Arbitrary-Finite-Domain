import Holant.MachineScanTrial
import Holant.MachineScanLabelTrial
import Holant.ClassicalScanRun

/-! The only information carried between rounds is the current
copy tensor and the exchange gate of each numbered slot. All masks
are reconstructed as products of these gates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker Classical

variable {X Y Z R I J K Ω : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R] [Field K] [Field Ω]

structure Page (d : ℕ) (Y K : Type) where
  count : ℕ
  copy : Matrix (Y × Y) (Y × Y) K
  cell : Fin d → Matrix (Y × Y) (Y × Y) K

namespace Page
variable {d : ℕ}

def whole (M : Matrix (Y × Y) (Y × Y) K) : Page d Y K where
  count := 1
  copy := M
  cell _ := M.submatrix (Equiv.prodComm Y Y) id

def split (p : Page d Y K) (k : Fin d) (M : Matrix (Y × Y) (Y × Y) K) : Page d Y K where
  count := p.count + 1
  copy := p.copy
  cell j := if j = k then M else if j.val = p.count then M * p.cell k else p.cell j

def dual (p : Page d Y K) : Page d Y K :=
  ⟨p.count,p.copyᵀ,fun i => (p.cell i)ᵀ⟩

omit [Fintype Y] [DecidableEq Y] [Field K] in
theorem dual_dual (p : Page d Y K) : p.dual.dual = p := rfl

def slot (p : Page d Y K) (k : Fin d) :=
  if k.val < p.count then p.cell k else p.copy

def mask (p : Page d Y K) (l : List (Fin d)) :=
  (l.map p.slot).prod * p.copy

end Page

namespace BasisMap
open Slot
variable {a : BasisMap X Y Ω} {π : Place Ω} {ρ : K →+* Ω}
    {M : Channel.Op (X × X)} {N : Matrix (Y × Y) (Y × Y) K}

theorem push_switch (a : BasisMap X Y Ω) (P : Matrix (X × X) (X × X) Ω) :
    (a.pair a).push (P.submatrix (Equiv.prodComm X X) id) =
      ((a.pair a).push P).submatrix (Equiv.prodComm Y Y) id := by
  have g : (a.pair a).u.submatrix id (Equiv.prodComm X X) =
      (a.pair a).u.submatrix (Equiv.prodComm Y Y) id := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact mul_comm _ _
  rw [push,push]
  have q : (a.pair a).u * P.submatrix (Equiv.prodComm X X) id =
      (a.pair a).u.submatrix id (Equiv.prodComm X X) * P := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (Equiv.prodComm X X)]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [q,g]
  rfl

theorem Holds.whole (h : (a.pair a).Holds π ρ M N) :
    (a.pair a).Holds π ρ (flipGate (Equiv.prodComm X X) * M)
      (N.submatrix (Equiv.prodComm Y Y) id) := by
  obtain ⟨T,⟨U,rfl,rfl⟩,e⟩ := h
  refine ⟨_,⟨U.submatrix (Equiv.prodComm X X) id,?_,rfl⟩,?_⟩
  · exact Matrix.ext fun i j => (Slot.flip_mul (Equiv.prodComm X X) (U.map π.A.subtype) i j).symm
  change (N.map ρ).submatrix (Equiv.prodComm Y Y) id =
    (a.pair a).push ((U.map π.reduce).submatrix (Equiv.prodComm X X) id)
  rw [push_switch,e]

end BasisMap
end Holant.Oracle.Chart.Transfer
