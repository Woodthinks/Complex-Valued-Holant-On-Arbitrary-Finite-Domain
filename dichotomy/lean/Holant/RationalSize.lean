import Holant.Bounds
import Holant.Size
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas

/-! Bounding the actual binary rational encoding after basis conversion.
The unreduced common denominator is convenient for size estimates.
Canonical reduction can only shorten its numerator and denominator. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Encoding
open Oracle Integral Bounds Residues

theorem bits_of_le_pow {n k : ℕ} (h : n ≤ 2^k) : n.bits.length ≤ k + 1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

theorem integer_length {i : ℤ} {k : ℕ} (h : i.natAbs ≤ 2^k) : (integer i).length ≤ k + 2 := by
  cases i with
  | ofNat n => exact Nat.succ_le_succ (bits_of_le_pow h)
  | negSucc n => exact Nat.succ_le_succ (bits_of_le_pow ((Nat.le_succ n).trans h))

theorem unreduced (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num.natAbs ≤ a.natAbs ∧ (Rat.divInt a b).den ≤ b.natAbs := by
  constructor
  · by_cases ha : a = 0
    · simp [ha,Rat.divInt_eq_div]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd _ hb))
  · have e := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) e

theorem division_length {a b : ℤ} {k : ℕ} (hb : b ≠ 0)
    (hn : a.natAbs ≤ 2^k) (hd : b.natAbs ≤ 2^k) :
    (rational ((a : ℚ) / (b : ℚ))).length ≤ 3*k + 6 := by
  obtain ⟨u,v⟩ := unreduced a b hb
  rw [Rat.intCast_div_eq_divInt, rational,push_length]
  have i := integer_length (u.trans hn)
  have j := bits_of_le_pow (v.trans hd)
  omega

variable {I : Type} [Fintype I]

theorem linear_fraction (c z : I → ℤ) (a b : ℤ) (ha : a ≠ 0)
    (u : I → ℚ) (h : ∀ i, (c i : ℚ) = a * u i) :
    (b : ℚ)⁻¹ * (∑ i, (z i : ℚ) * u i) = ((∑ i, z i * c i : ℤ) : ℚ) / ((a*b : ℤ) : ℚ) := by
  rw [Int.cast_sum,Int.cast_mul,div_mul_eq_div_div]
  simp only [Int.cast_mul,h]
  have he : ∀ i, (z i : ℚ) * (a * u i) = a * ((z i : ℚ) * u i) := fun i => by ring
  simp only [he, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha),div_eq_inv_mul]

theorem linear_length (c : I → ℤ) (a : ℤ) (ha : a ≠ 0)
    (u : I → ℚ) (h : ∀ i, (c i : ℚ) = a * u i)
    (z : I → ℤ) (b : ℤ) (hb : b ≠ 0) (m : ℕ)
    (hz : ∀ i, (z i).natAbs ≤ 2^m) (hd : b.natAbs ≤ 2^m) :
    (rational ((b : ℚ)⁻¹ * ∑ i, (z i : ℚ) * u i)).length ≤
      3 * (m + ((∑ i, (c i).natAbs) + a.natAbs)) + 6 := by
  rw [linear_fraction c z a b ha u h]
  apply division_length (mul_ne_zero ha hb)
  · rw [pow_add]
    apply le_trans (Int.natAbs_sum_le Finset.univ _)
    refine le_trans ?_ (Nat.mul_le_mul_left (2^m)
      ((Nat.le_add_right (∑ i, (c i).natAbs) a.natAbs).trans Nat.lt_two_pow_self.le))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ (hz i)
  · rw [Int.natAbs_mul, mul_comm,pow_add]
    exact Nat.mul_le_mul hd ((Nat.le_add_left a.natAbs _).trans Nat.lt_two_pow_self.le)

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem coordinate_expression (T : Model F) (j : Fin (Coordinates.dim F)) :
    ∃ u : T.Index → ℚ, ∀ G : Instance F, 0 < G.vertices →
      Coordinates.output G j = (((T.denom ^ G.vertices : ℤ) : ℚ))⁻¹ *
        ∑ i, (coordinate T G i : ℚ) * u i := by
  obtain ⟨A,hA⟩ := T.rational_conversion
  refine ⟨fun i => A i j, fun G hn => ?_⟩
  have e := hA G hn (bad T) (Int.natAbs_ne_zero.mpr (exceptional_ne T)) (T.residue G) (fun _ _ => rfl)
  rw [← e]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,zsmul_eq_mul]
  simp only [fun i => coordinate_eq_crt T G hn i (T.residue G) (fun _ _ => rfl)]
  rfl

theorem coordinate_length (F : Alphabet D) (j : Fin (Coordinates.dim F)) :
    ∃ k : ℕ, ∀ G : Instance F, (rational (Coordinates.output G j)).length ≤ k * (G.size + 1) := by
  let T := model F
  obtain ⟨u,hu⟩ := coordinate_expression T j
  obtain ⟨a,ha,c,hc⟩ := Coordinates.clear_rationals u
  let C := (∑ i, (c i).natAbs) + a.natAbs
  let U := (rational ((Coordinates.basis F).equivFun 1 j)).length
  refine ⟨3 * cost T + (3*C + 6) + U,fun G => ?_⟩
  by_cases e : G.vertices = 0
  · have h : Coordinates.value G = 1 := Subtype.ext (empty_partition G e)
    unfold Coordinates.output
    rw [h]
    exact (Nat.le_add_left U _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hn := Nat.pos_of_ne_zero e
  have hz (i : T.Index) : (coordinate T G i).natAbs ≤ 2 ^ (cost T * (G.size+1)) := by
    refine ((coordinate_bound T G hn i).trans (radius_bound T G)).trans ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold cost; omega))
  rw [hu G hn]
  refine (linear_length c a ha u hc _ _ (pow_ne_zero _ T.denom_ne) _ hz (denominator_bound T G)).trans ?_
  change 3 * (_ + C) + 6 ≤ _
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc 3]
  have he : 3*C+6 ≤ (3*C+6)*(G.size+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos G.size)
  omega

theorem target_linear (F : Alphabet D) :
    ∃ k : ℕ, ∀ G : Instance F, (target G).length ≤ k * (G.size + 1) := by
  choose c hc using coordinate_length F
  refine ⟨∑ i, (2*c i+1), fun G => ?_⟩
  rw [target,answer,vector_length,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have h := hc i G
  omega

end Holant.Encoding
