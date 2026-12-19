import Holant.ChannelFlagRational
import Holant.ChannelFlagRigid

/-!
# Selecting rounded coordinates by comparisons over the rationals

A chamber is indexed by a basis B. For every sample chart a triangular
test chooses the relative permutation. The candidate comparisons use
rational coefficients only. Their finite minimum gives the common
moment readout, independently of the choice of permutations and ties.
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


def bill {n : ℕ} (g w : Fin n → ℚ) : ℚ := ∑ i, (w i*w i - 2*(w i*g i))

theorem bill_cast {n : ℕ} (g w : Fin n → ℚ) :
    (bill g w : ℝ) = loss (fun i => g i) (fun i => w i) := by simp [bill,loss]

def Eligible {n : ℕ} (w : Fin n → ℚ) := (∀ i, -1 ≤ w i ∧ w i ≤ 1) ∧ Monotone w

theorem eligible_iff {n : ℕ} (w : Fin n → ℚ) :
    Eligible w ↔ Box (fun i => (w i : ℝ)) ∧ Monotone (fun i => (w i : ℝ)) := by
  unfold Eligible Box
  apply and_congr
  · exact forall_congr' fun i => by dsimp only; norm_cast
  · simp [Monotone]

namespace Distribution

variable {P : Patch K V} {s : ℚ} {M : Ledger K V} {p : P.Chart → ℝ}
  {x : P.Rates} (d : P.Distribution s M p (fun b j i => x b j i)) (hs : 0 < (s : ℝ))
  (j : P.Occ) (e : Law.Axis K (V (P.edge j)) → P.Chart → Equiv.Perm (P.Idx j))
  (he : ∀ B b, Aligned B (b j) (e B b))

include d hs he in
theorem selected {B : Law.Axis K (V (P.edge j))} {w : P.Idx j → ℚ}
    (hw : Eligible w)
    (minimal : ∀ (C : Law.Axis K (V (P.edge j))) (t : P.Idx j → Finset (P.Idx j)),
      let u := P.values s x j (e C) t
      Eligible u → bill (P.coefficients s x j (e B)) w ≤ bill (P.coefficients s x j (e C)) u) :
    Sorted (readout s M (P.edge j)) B ∧
      ∀ i, (readout s M (P.edge j)).ht (B i) = w i := by
  obtain ⟨hb,hm⟩ := (eligible_iff w).mp hw
  have hsort := sorted_frame B hb hm
  have ht : frame B (fun i => (w i : ℝ)) hb = readout s M (P.edge j) := by
    rw [d.moment hs]
    apply (d.law hs).winner (fun b => (d.localTest b).flag j)
      (c := fun b => b j) (fun b _ => (d.localTest b).sorted j) e he hsort
    intro C t
    simp only [d.coefficients_eq hs,d.trial_eq hs,frame_at]
    intro h₁ h₂
    rw [← bill_cast,← bill_cast,Rat.cast_le]
    exact minimal C t ((eligible_iff _).mpr ⟨h₁,h₂⟩)
  rw [← ht]
  exact ⟨hsort,frame_at _ _ _⟩

include d hs he in
theorem candidate_exists :
    ∃ (B : Law.Axis K (V (P.edge j))) (t : P.Idx j → Finset (P.Idx j)),
      Eligible (P.values s x j (e B) t) := by
  obtain ⟨B,t,h,h₀⟩ := d.candidate hs j
  refine ⟨B,t,(eligible_iff _).mpr ?_⟩
  rw [show (fun i => (P.values s x j (e B) t i : ℝ)) =
      (fun i => (readout s M (P.edge j)).ht (B i)) from (funext (h₀ _ (he B))).symm]
  exact ⟨coordinate_box _ _,h.2⟩

end Distribution

end Patch

namespace Program

open Poly

variable {G : W → Patch K V} [Fintype (Column G)]
  {x : Column G → ℚ} {a : Mark G}

omit [∀ e, FiniteDimensional K (V e)] in
theorem witness_scale (h : Feasible (matrix G (pin G a)) (lift x))
    (hw : Witness G a (lift x)) : 0 < (x (scale G) : ℝ) := by
  obtain ⟨j,i,k,_,hgap⟩ := hw
  have d := (matrix_iff.mp h a.1).1
  have hp : 0 < lift x (mass G a.1 a.2) := by
    have h₁ := ((d.localTest a.2).bound j i).1
    have h₂ := ((d.localTest a.2).bound j k).2
    linarith
  change 0 < lift x (scale G)
  rw [← d.total]
  exact hp.trans_le (single_le_sum (f := fun b => lift x (mass G a.1 b))
    (fun b _ => (d.localTest b).pos) (mem_univ _))

theorem witness_rational (h : Feasible (matrix G (pin G a)) (lift x))
    (hw : Witness G a (lift x)) (v : W) (j : (G v).Occ) (u : V ((G v).edge j)) :
    ∃ q : ℚ, (recovered G (lift x) ((G v).edge j)).ht u = q := by
  have d : (G v).Distribution (x (scale G)) (fun e r => lift x (entry G e r))
      (fun b => lift x (mass G v b)) (fun b j i => ↑(x (wt G v b j i))) :=
    (matrix_iff.mp h v).1
  exact Patch.Distribution.rational (x := fun b j i => x (wt G v b j i))
    d (witness_scale h hw) j u


end Program

end Holant.Channel.Filtration