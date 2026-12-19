import Holant.MachineWeylLattice

/-!
# Fourier inversion in an arbitrary valuation lattice

The translated characters span every elementary matrix over the
valuation ring as soon as the character-group order is a unit.
Thus every product of one forward and one backward chart entry
belongs to the ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Finset Quadratic

variable {D G B I : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup B]
  (O : ValuationSubring ℂ)
  (P : Characters G B ℂ)

omit [DecidableEq G] in
theorem integral_phase (b : B) (x : G) : P.val b x ∈ O := by
  have hp (n : ℕ) : P.val b (n • x) = P.val b x ^ n := by
    induction n with
    | zero => rw [zero_smul,P.zero,pow_zero]
    | succ n ih => rw [succ_nsmul,P.add,ih,pow_succ]
  have eq : O.valuation (P.val b x) = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (show Fintype.card G ≠ 0 from Fintype.card_pos.ne')).mp
    rw [← map_pow,← hp,card_nsmul_eq_zero,P.zero,map_one,one_pow]
  exact (O.valuation_le_one_iff _).mp eq.le

theorem integral_action (b : B) (x : G) (i j : G) : P.action x b i j ∈ O := by
  change (if i = j+x then P.val b j else (0 : ℂ)) ∈ O
  split
  · exact integral_phase O P b j
  exact zero_mem _

variable [Fintype B]
  {U : Matrix D G ℂ} {V : Matrix G D ℂ}
  {Q : I → Matrix (D × D) (D × D) ℂ}
  {P : Characters G B ℂ}

omit [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B] in
theorem expectation_entry (a : G) (b : B) (i j : D) :
    (U * P.action a b * V) i j =
      P.expectation (fun t => V t j) (fun t => U i t) a b := by
  rw [Matrix.mul_assoc,← Characters.expect]
  rfl

theorem Coordinates.integral (hc : Coordinates Q U V P)
    (hq : ∀ l i j, Q l i j ∈ O)
    (hr : ∀ l, ∃ M N, Pair (Q l) M N (Fintype.card D : ℂ)⁻¹)
    (hb : (Fintype.card B : ℂ)⁻¹ ∈ O) (i j : D) (x y : G) :
    U i x * V y j ∈ O := by
  have h (b : B) : P.expectation (fun t => V t j) (fun t => U i t) (x-y) b *
      P.val b (-y) ∈ O := by
    obtain ⟨l,e⟩ := hc.line (x-y) b
    obtain ⟨M,N,hp⟩ := hr l
    rw [← expectation_entry]
    exact mul_mem (representative O hp (hq l) hc.forward hc.inverse
      (integral_action O P _ _) e i j) (integral_phase O P b _)
  have a : (∑ b, P.expectation (fun t => V t j) (fun t => U i t) (x-y) b *
      P.val b (-y)) ∈ O := sum_mem (fun b _ => h b)
  rw [P.inversion,add_sub_cancel] at a
  have hc' : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simpa only [← mul_assoc,inv_mul_cancel₀ hc',one_mul] using mul_mem hb a

end Holant.Oracle.Chart.Weyl
