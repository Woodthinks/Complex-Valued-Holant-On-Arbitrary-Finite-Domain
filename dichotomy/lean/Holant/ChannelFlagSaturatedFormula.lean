import Holant.ClassicalToralCorrection
import Holant.EmpiricalScale
import Holant.ChannelFlagScanAt

/-! The inverse of the fourth-root correction is a unit on all used labels.
Unused labels may be assigned the value one. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge Finset
open Holant.Pauli.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)} (r : N.Toral)


open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (kind Multiple)

def quarter (Z : Set ℂ) (a : ℝ) : ℂ :=
  if (Real.exp a : ℂ) ∈ Z then (Real.exp (a/4) : ℂ) else 1

theorem quarter_good {k : Type} [Field k] (v : Descent.Place k)
    {Z : Set ℂ} (hz : ∀ x ∈ Z,x ≠ 0 → Good v x) (a : ℝ) : Good v (quarter Z a) := by
  rw [quarter]
  split
  next h =>
    have ht : (Real.exp (a/4) : ℂ) ^ 4 = (Real.exp a : ℂ) := by
      rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
      congr 2
      norm_num
      ring
    rw [Good]
    apply (pow_left_inj₀ zero_le zero_le (by decide : (4:ℕ) ≠ 0)).mp
    rw [← map_pow,ht,one_pow]
    exact hz _ h (by simp)
  simp [Good]

theorem quarter_star (Z : Set ℂ) (a : ℝ) : star (quarter Z a) = quarter Z a := by
  rw [quarter]
  split
  · exact Complex.conj_ofReal _
  exact star_one _

variable {Z : Set ℂ} (z : ∀ v,Directions (r.localDirections v))

def quarterFactor (Z : Set ℂ) (v : V) (x : I v → D) :=
  ∏ j, quarter Z ((z v j).val (x j))

theorem quarterFactor_good {k : Type} [Field k] (v : Descent.Place k)
    (hz : ∀ x ∈ Z,x ≠ 0 → Good v x) (u : V) (x : I u → D) :
    Good v (r.quarterFactor z Z u x) ∧ Good v (star (r.quarterFactor z Z u x)) := by
  simp only [quarterFactor,star_prod,quarter_star,and_self]
  rw [Good,map_prod]
  exact prod_eq_one fun j _ => quarter_good v hz _

variable (w t : ∀ v,Directions (r.localDirections v))

theorem quarter_ratio (hz : ∀ v i x,(Real.exp ((z v i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈ Z)
    (v : V) (x : Config (Local I N.Kept v)) :
    let s := fun i => r.a ⟨v,i⟩ (x i)
    r.multiplier (w v) (t v) s = r.quarterFactor z Z v s *
      r.multiplier (r.adjust (w v) (z v)) (t v) s := by
  let s := fun i => r.a ⟨v,i⟩ (x i)
  have he : r.quarterFactor z Z v s =
      (Real.exp (∑ i,(z v i).val (s i)/4) : ℂ) := by
    rw [quarterFactor,Real.exp_sum,Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => ite_eq_left (hz _ _ _)
  have hs : 1/2 * ∑ i,(w v i).val (s i) = (∑ i,(z v i).val (s i)/4) +
      1/2 * ∑ i,(r.adjust (w v) (z v) i).val (s i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change 1/2 * (w v i).val (s i) = (z v i).val (s i)/4 +
      1/2 * ((w v i).val (s i) - (1/2 : ℝ) * (z v i).val (s i))
    ring
  dsimp only
  rw [he,multiplier,multiplier,hs,Real.exp_add,Complex.ofReal_mul]
  ac_rfl

variable {pin : (Σ v,I v) ≃ C × Bool}

theorem quarter_chart (h : Aligned N.sides pin)
    (hz : ∀ v i x,(Real.exp ((z v i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈ Z) :
    Multiple pin (r.refined pin) (r.quarterFactor z Z)
      (N.pad (r.coordinatesAt (fun v => r.adjust (w v) (z v)) t))
      (N.pad (r.coordinatesAt w t)) := by
  intro v x
  by_cases hx : ∃ y,N.codeWord v y = x
  · obtain ⟨y,rfl⟩ := hx
    have he : kind pin (r.refined pin) v (N.codeWord v y) = fun i => r.a ⟨v,i⟩ (y i) :=
      funext fun i => r.refined_code h _ _
    rw [he,N.pad_apply,N.pad_apply,coordinatesAt,coordinatesAt,
      r.read_phased,r.read_phased,r.quarter_ratio z w t hz v y,mul_assoc]
  simp [pad,hx]

end Holant.Pauli.Sites.Toral
