import Holant.MachineScanDrop
import Holant.MachineScanPush

/-! The split test is a trace polynomial and hence can be tested
in the available gauge and residue characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Slot Descent
open scoped Kronecker Classical

variable {X Y J K : Type} [Fintype X] [Fintype Y] [Fintype J] [Field K] {v : Place K}

def signal (C G T : Matrix X X K) := trace C - trace T - trace (T * G) + trace G

theorem Along.trace_pair {C : Channel.Op X} {T : Matrix X X K} (h : Along v C T) :
    Scalar v (trace C) (trace T) := by
  obtain ⟨M,rfl,rfl⟩ := h
  exact ⟨trace M,by rw [Matrix.trace,map_sum]; rfl,by rw [Matrix.trace,map_sum]; rfl⟩

theorem Scalar.add {x y : ℂ} {a b : K} (h : Scalar v x a) (g : Scalar v y b) :
    Scalar v (x + y) (a + b) := by
  obtain ⟨c,rfl,rfl⟩ := h
  obtain ⟨d,rfl,rfl⟩ := g
  exact ⟨c+d,map_add _ _ _,map_add _ _ _⟩

theorem Scalar.number {x : K} {n : ℕ} (h : Scalar v (n : ℂ) x) : x = n := by
  obtain ⟨c,hc,rfl⟩ := h
  have g : c = (n : v.A) := Subtype.ext (hc.trans (map_natCast v.A.subtype _).symm)
  rw [g,map_natCast]

theorem signal_move [DecidableEq X] {U : Matrix Y X K} {V : Matrix X Y K}
    (vu : V * U = 1) (C G T : Matrix X X K) :
    signal (U * C * V) (U * G * V) (U * T * V) = signal C G T := by
  have z (L : Matrix X X K) : trace (U * L * V) = trace L := by
    rw [trace_mul_comm,← Matrix.mul_assoc,vu,Matrix.one_mul]
  rw [signal,signal,combine vu,z,z,z,z]

variable {E : J → Channel.Op X} {L : Slot.Grid E} {i : L.I}
  {C G T : Matrix (X × X) (X × X) K}

theorem lower {p : ℕ} [CharP K p] (hp : Fintype.card X ^ 2 < p)
    (h : Conditional.Sectors E) (u : Slot.Grid.Cut L i) (a : Along v (L.gate ∅) C)
    (b : Along v (L.gate {i}) G) (c : Along v (u.nextGrid.gate {none}) T) :
    u.nextGrid.cost < L.cost ↔ signal C G T ≠ 0 := by
  have s := ((a.trace_pair.sub c.trace_pair).sub (c.mul b).trace_pair).add b.trace_pair
  erw [Grid.Score.reading u h] at s
  rw [Grid.Score.drop,signal,s.number]
  let n := Grid.Score.count u.nextGrid none (some none)
  have le : n < p := (Grid.Score.bound u.nextGrid none (some none) h).trans_lt hp
  constructor
  · intro nz z
    exact le.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((CharP.cast_eq_zero_iff K p n).mp z))
  intro nz z
  exact nz (by rw [z,Nat.cast_zero])

end Holant.Oracle.Chart.Transfer
