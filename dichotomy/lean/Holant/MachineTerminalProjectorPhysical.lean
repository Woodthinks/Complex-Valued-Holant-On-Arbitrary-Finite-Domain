import Holant.MachineTerminalProjector
import Holant.MachineScanPairedInitial

/-! The numerical projector computed from a terminal exchange is the
specialization of the characteristic-zero matrix-space sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker

variable {X Y K Ω : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Field K] [Field Ω] {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap X Y Ω}

theorem push_trace (a : BasisMap X Y Ω) (T : Matrix X X Ω) : (a.push T).trace = T.trace := by
  rw [BasisMap.push,Matrix.trace_mul_comm,← Matrix.mul_assoc,a.vu,Matrix.one_mul]

theorem BasisMap.Holds.turnExchange {M : Channel.Op (X × X)} {N : Matrix (Y × Y) (Y × Y) K}
    (h : (a.pair a).Holds π ρ M N) :
    (a.pair a.dual).Holds π ρ (turnExchange M) (turnExchange N) := by
  obtain ⟨T,⟨L,rfl,rfl⟩,e⟩ := h
  refine ⟨Transfer.turnExchange (L.map π.reduce),⟨Matrix.of (fun p q => L (p.1,q.2) (p.2,q.1)),rfl,rfl⟩,?_⟩
  rw [turnExchange_map ρ,e]
  exact turnExchange_push a.u a.v _

theorem trace_map_exchange {A L : Type} [Fintype A] [Field L]
    (u : K →+* L) (M : Matrix A A K) : (M.map u).trace = u M.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]

theorem normalizeExchange_map {A L : Type} [Fintype A] [Field L]
    (u : K →+* L) (M : Matrix (A × A) (A × A) K) :
    (normalizeExchange M).map u = normalizeExchange (M.map u) := by
  ext i j
  simp only [normalizeExchange,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_div₀,
    trace_map_exchange,← Matrix.map_mul]

theorem Scalar.identify {z : ℂ} {u t : Ω} (h : Scalar π z u) (k : Scalar π z t) : u = t := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := k
  exact congrArg π.reduce (Subtype.ext (hb.trans hc.symm))

theorem BasisMap.Holds.normalizedExchange {M : Channel.Op (X × X)} {N : Matrix (Y × Y) (Y × Y) K}
    {d n : ℕ} (hm : (d : Ω) ≠ 0) (hn : (n : Ω) ≠ 0)
    (idem : M * M = M) (tr : M.trace = n)
    (h : (a.pair a.dual).Holds π ρ ((d : ℂ) • M) N) :
    (a.pair a.dual).Holds π ρ M (normalizeExchange N) := by
  obtain ⟨T,hT,e⟩ := h
  let S := (d : Ω)⁻¹ • T
  have hd : Scalar π ((d : ℂ)⁻¹) ((d : Ω)⁻¹) := (Scalar.nat π d).inv hm
  have id : (d : ℂ) ≠ 0 := (Scalar.nat π d).source_ne hm
  have hS : Along π M S := by
    simpa only [S,smul_smul,inv_mul_cancel₀ id,one_smul] using hT.smul hd
  have hT' : T = (d : Ω) • S := by
    simp only [S,smul_smul,mul_inv_cancel₀ hm,one_smul]
  have sq : S * S = S := Images.same_value (idem ▸ hS.mul hS) hS
  have trace : S.trace = (n : Ω) := Scalar.identify (tr ▸ hS.trace_pair) (Scalar.nat π n)
  let u := a.pair a.dual
  have hq : u.push S * u.push S = u.push S := by rw [← u.push_mul,sq]
  have nz : (u.push S).trace ≠ 0 := by rwa [push_trace,trace]
  refine ⟨S,hS,?_⟩
  change (normalizeExchange N).map ρ = u.push S
  rw [normalizeExchange_map,e,hT']
  have hs : u.push ((d : Ω) • S) = (d : Ω) • u.push S := by
    simp only [BasisMap.push,Matrix.mul_smul,Matrix.smul_mul]
  rw [hs,normalizeExchange_smul hm hq nz]

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Slot.Grid
open Matrix Channel Oracle.Chart.Transfer Descent Conditional Hilbert
open scoped Kronecker

variable {X Y J K Ω : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [Field K] [Field Ω] {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap X Y Ω}
  {E : J → Op X} (L : Grid E) (i : L.I) (j : J)

theorem matrixSector_terminal (h : Sectors E)
    (hm : (Fintype.card (rest (L.T j) i) : Ω) ≠ 0)
    (hn : (Fintype.card (L.T j i × L.T j i) : Ω) ≠ 0)
    {P : Matrix Y Y K} {T : Matrix (Y × Y) (Y × Y) K}
    (hp : a.Holds π ρ (E j) P)
    (ht : (a.pair a).Holds π ρ (L.gate {i}) T) :
    (a.pair a.dual).Holds π ρ (L.matrixSector i j) (slotProjector P T) := by
  have u := (hp.kronecker_self.mul ht).turnExchange
  have eq : turnExchange ((E j ⊗ₖ E j) * L.gate {i}) =
      (Fintype.card (rest (L.T j) i) : ℂ) • L.matrixSector i j := by
    rw [← L.position_range i j,L.on_label i h j]
    exact turn_space _
  rw [eq] at u
  unfold slotProjector
  apply u.normalizedExchange hm hn (projection (L.position_iso i j))
  change (lift (L.position i j) * (lift (L.position i j))ᴴ).trace = _
  rw [Matrix.trace_mul_comm,Hilbert.iso (L.position_iso i j),Matrix.trace_one]

theorem matrixSector_terminal_large {p : ℕ} [CharP Ω p] (large : Fintype.card X ^ 2 < p)
    (h : Sectors E) {P : Matrix Y Y K} {T : Matrix (Y × Y) (Y × Y) K}
    (hp : a.Holds π ρ (E j) P) (ht : (a.pair a).Holds π ρ (L.gate {i}) T) :
    (a.pair a.dual).Holds π ρ (L.matrixSector i j) (slotProjector P T) := by
  have cardUnit (r : ℕ) (pos : 0 < r) (lt : r < p) : (r : Ω) ≠ 0 := fun he =>
    lt.not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff Ω p r).mp he))
  have whole := Matrix.rank_mul_le_right (L.position i j)ᴴ (L.position i j)
  rw [L.position_iso i j,Matrix.rank_one] at whole
  have hcard := whole.trans (Matrix.rank_le_card_height (L.position i j))
  rw [Fintype.card_prod] at hcard
  have left : 0 < Fintype.card (L.T j i) := Fintype.card_pos
  have right : 0 < Fintype.card (rest (L.T j) i) := Fintype.card_pos
  have spectator : Fintype.card (rest (L.T j) i) ≤ Fintype.card X :=
    (Nat.le_mul_of_pos_left _ left).trans hcard
  have active : Fintype.card (L.T j i) ≤ Fintype.card X :=
    (Nat.le_mul_of_pos_right _ right).trans hcard
  have xsq : Fintype.card X * Fintype.card X < p := by simpa only [pow_two] using large
  have large' : Fintype.card X < p :=
    (Nat.le_mul_of_pos_left _ (left.trans_le active)).trans_lt xsq
  have hsq : Fintype.card (L.T j i × L.T j i) < p := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul active active).trans_lt xsq
  exact L.matrixSector_terminal i j h (cardUnit _ right (spectator.trans_lt large'))
    (cardUnit _ Fintype.card_pos hsq) hp ht

end Holant.Pauli.Slot.Grid
