import Holant.ChannelFlagDistribution

/-!
# Rational recovery from the weighted columns

The division by a chart mass cancels. Each chamber uses the permuted
weighted columns and one division by the common total mass. Equal
coordinates in a winning chamber are rational block averages.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

variable [∀ e, Finite (V e)] [∀ e, FiniteDimensional K (V e)]

namespace Patch


abbrev Rates (P : Patch K V) := ∀ _ : P.Chart, ∀ j : P.Occ, P.Idx j → ℚ

def coefficients (P : Patch K V) (s : ℚ) (x : P.Rates)
    (j : P.Occ) (e : P.Chart → Equiv.Perm (P.Idx j)) (i : P.Idx j) : ℚ :=
  (∑ b, x b j (e b i)) / s

def values (P : Patch K V) (s : ℚ) (x : P.Rates)
    (j : P.Occ) (e : P.Chart → Equiv.Perm (P.Idx j))
    (t : P.Idx j → Finset (P.Idx j)) (i : P.Idx j) : ℚ :=
  (∑ k ∈ t i, P.coefficients s x j e k) / (t i).card

namespace Distribution

variable {P : Patch K V} {s : ℚ} {M : Ledger K V} {p : P.Chart → ℝ}
  {x : P.Rates} (d : P.Distribution s M p (fun b j i => x b j i)) (hs : 0 < (s : ℝ))

omit [∀ e, FiniteDimensional K (V e)] in
theorem coefficients_eq (j : P.Occ) (e : P.Chart → Equiv.Perm (P.Idx j)) :
    (d.law hs).profile (fun b => (d.localTest b).flag j) (fun b => b j) e =
      fun i => (P.coefficients s x j e i : ℝ) := by
  funext i
  simp only [Law.profile,Law.avg,coefficients,Rat.cast_div,Rat.cast_sum]
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [← (d.localTest b).mass_value j (e b i)]
  simp only [law,div_eq_mul_inv]
  ring

omit [∀ e, FiniteDimensional K (V e)] in
theorem trial_eq (j : P.Occ) (e : P.Chart → Equiv.Perm (P.Idx j))
    (t : P.Idx j → Finset (P.Idx j)) :
    (d.law hs).trial (fun b => (d.localTest b).flag j) (fun b => b j) e t =
      fun i => (P.values s x j e t i : ℝ) := by
  funext i
  simp only [Law.trial,d.coefficients_eq hs,mean,values,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast]

include d hs in
theorem candidate (j : P.Occ) :
    ∃ (B : Law.Axis K (V (P.edge j))) (t : P.Idx j → Finset (P.Idx j)),
      Sorted (readout s M (P.edge j)) B ∧
      ∀ e : P.Chart → Equiv.Perm (P.Idx j), (∀ b, Aligned B (b j) (e b)) →
        ∀ i, (readout s M (P.edge j)).ht (B i) = P.values s x j e t i := by
  rw [d.moment hs]
  obtain ⟨B,t,hB,ht⟩ := (d.law hs).candidate (fun b => (d.localTest b).flag j)
    (c := fun b => b j) (fun b _ => (d.localTest b).sorted j)
  refine ⟨B,t,hB,fun e he i => ?_⟩
  rw [ht e he i,d.trial_eq hs]

include d hs in
theorem rational (j : P.Occ) (v : V (P.edge j)) :
    ∃ q : ℚ, (readout s M (P.edge j)).ht v = q := by
  by_cases hv : v = 0
  · refine ⟨-2,?_⟩
    simp [hv,Flag.zero]
  obtain ⟨B,t,hB,ht⟩ := d.candidate hs j
  choose e he using fun b : P.Chart => aligned_exists B (b j)
  obtain ⟨i,_,hi⟩ := hB.1.attains hv
  exact ⟨_,hi.trans (ht e he i)⟩

end Distribution

end Patch

end Holant.Channel.Filtration