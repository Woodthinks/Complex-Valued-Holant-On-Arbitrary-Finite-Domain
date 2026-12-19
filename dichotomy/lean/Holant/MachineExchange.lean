import Holant.MachineMatrixSpectrum
import Mathlib.Algebra.CharP.Basic

/-!
# Removing spectator multiplicities

When the characteristic exceeds twice the physical size, the inverse
squares of all possible positive multiplicities are distinct. Fixed
Lagrange filters recover the unweighted exchange tensor. Squaring it
then gives the exact sector copy tensor. The filters are evaluated
on the trace projector, so a proper support causes no extra term.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
namespace Multiplicity
variable {X k : Type} [Fintype X] [Field k] {d : ℕ}

def weight (k : Type) [Field k] (r : ℕ) : k := (r : k)⁻¹ ^ 2

def Distinct (k : Type) [Field k] (d : ℕ) : Prop :=
  ∀ a ≤ d, ∀ b ≤ d, a ≠ b → weight k a ≠ weight k b

theorem large (p : ℕ) [CharP k p] (h : 2 * d < p) : Distinct k d := by
  intro a ha b hb ne e
  unfold weight at e
  rw [inv_pow,inv_pow,inv_inj] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
  · exact ne (CharP.natCast_injOn_Iio k p (show a < p by omega) (show b < p by omega) e)
  · have z : ((a+b : ℕ) : k) = 0 := by rw [Nat.cast_add,e,neg_add_cancel]
    have q := Nat.le_of_dvd (show 0 < a+b by omega) ((CharP.cast_eq_zero_iff k p (a+b)).mp z)
    omega

def filter (Q : Matrix X X k) (b : ℕ) : List ℕ → Matrix X X k
  | [] => Q
  | c :: cs =>
    let U := filter Q b cs
    (weight k b - weight k c)⁻¹ • (Q * Q * U - weight k c • U)

def scale (k : Type) [Field k] (b t : ℕ) : List ℕ → k
  | [] => (t : k)⁻¹
  | c :: cs =>
    (weight k b - weight k c)⁻¹ * ((weight k t - weight k c) * scale k b t cs)

def rest (d b : ℕ) := ((Finset.range (d+1)).erase b).toList

def recover (d : ℕ) (Q : Matrix X X k) := ∑ b : Fin (d+1), (b.val : k) • filter Q b (rest d b)

theorem absent {t b : ℕ} {cs : List ℕ} (h : t ∈ cs) : scale k b t cs = 0 := by
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
    rw [scale]
    rcases List.mem_cons.mp h with rfl|h
    · rw [sub_self,zero_mul,mul_zero]
    · rw [ih h,mul_zero,mul_zero]

theorem present {b : ℕ} (g : Distinct k d) (hb : b ≤ d)
    (cs : List ℕ) (h : ∀ c ∈ cs, c ≤ d ∧ b ≠ c) :
    scale k b b cs = (b : k)⁻¹ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,ne⟩ := h c List.mem_cons_self
    rw [scale,← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr (g b hb c hc ne)),one_mul]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem collect (g : Distinct k d) {t : ℕ} (ht : t ≤ d) (hn : (t : k) ≠ 0) :
    (∑ b : Fin (d+1), (b.val : k) * scale k b t (rest d b)) = 1 := by
  let r : Fin (d+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [show r.val = t from rfl,present g ht _ ?_,mul_inv_cancel₀ hn]
    intro c hc
    simp only [rest,Finset.mem_toList,Finset.mem_erase,Finset.mem_range] at hc
    exact ⟨Nat.le_of_lt_succ hc.2,Ne.symm hc.1⟩
  · intro b _ ne
    have he : t ≠ b.val := fun e => ne (Fin.ext e.symm)
    rw [absent (by simp [rest,he,Nat.lt_succ_of_le ht] : t ∈ rest d b),mul_zero]

end Multiplicity
namespace Pieces
open Multiplicity
variable {I X k : Type} [Fintype I] [Fintype X] [Field k]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {D : ∀ i, A i → A i → Matrix X X k} {m : I → ℕ}
  (h : Pieces D m)
include h

theorem filtered (b : ℕ) (s : List ℕ) :
    Multiplicity.filter (normalized D m) b s =
      ∑ i, scale k b (m i) s • part D i := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [Multiplicity.filter,ih,Matrix.mul_sum,Finset.smul_sum,← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul,h.spectral,smul_smul,smul_smul,← sub_smul,smul_smul,scale]
    congr 1
    unfold weight
    ring

theorem recovered {d : ℕ} (g : Distinct k d) (hm : ∀ i, m i ≤ d) :
    recover d (normalized D m) = swap D := by
  simp only [recover,h.filtered,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_smul,collect g (hm i) (h.good i),one_smul]

end Pieces
end Holant.Oracle.Chart
