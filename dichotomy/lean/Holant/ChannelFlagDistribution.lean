import Holant.ChannelFlagPatch

/-!
# Shared moments and consistent rounding at all incidences

A real solution records the total mass, the local weighted coordinates
and one table of moments for each global block. The barycenter at an
incidence depends only on its block table. Hence the same flag works at
both incidences, including when they belong to the same vertex.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

abbrev Ledger (K : Type) [Field K] {E : Type} (V : E → Type)
    [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)] :=
  ∀ e, Testers K (V e) → ℝ

variable [∀ e, Finite (V e)] [∀ e, FiniteDimensional K (V e)]

def readout (s : ℝ) (M : Ledger K V) : Tuple K V :=
  fun e => rounded (fun r => M e r / s)

def record (x : Tuple K V) : Ledger K V :=
  fun e r => volume (restrict (x e) (test K r))

namespace Patch

variable {P : Patch K V} {b : P.Chart} {m : ℝ} {u : P.Vector}

theorem Sample.slice (h : P.Sample b m u) (j : P.Occ) (U : Submodule K (V (P.edge j))) :
    m * volume (restrict (h.flag j) U) = ∑ i ∈ pivotsOf (b j) U, u j i := by
  rw [volume_pivots (h.sorted j).1 (h.sorted j).2,mul_sum]
  exact Finset.sum_congr rfl fun _ _ => h.mass_value _ _

structure Distribution (P : Patch K V) (s : ℝ) (M : Ledger K V)
    (p : P.Chart → ℝ) (w : P.Chart → P.Vector) : Prop where
  total : ∑ b, p b = s
  localTest : ∀ b, P.Sample b (p b) (w b)
  entries : ∀ j (r : Testers K (V (P.edge j))),
    (∑ b, ∑ i ∈ pivotsOf (b j) (test K r), w b j i) = M (P.edge j) r

variable {s : ℝ} {M : Ledger K V} {p : P.Chart → ℝ} {w : P.Chart → P.Vector}

namespace Distribution

variable (d : P.Distribution s M p w) (hs : 0 < s)

def law : Law P.Chart where
  mass b := p b / s
  nonneg b := div_nonneg (d.localTest b).pos hs.le
  total := by simp only [div_eq_mul_inv,← sum_mul,d.total,mul_inv_cancel₀ hs.ne']

theorem moment (j : P.Occ) : readout s M (P.edge j) =
    (d.law hs).center (fun b => (d.localTest b).flag j) := by
  refine rounded_eq ⟨P.Chart,inferInstance,d.law hs,fun b => (d.localTest b).flag j,rfl,?_⟩
  intro r
  dsimp only
  rw [← d.entries j r,div_eq_mul_inv,Finset.sum_mul,Law.avg]
  refine sum_congr rfl fun b _ => ?_
  rw [← (d.localTest b).slice]
  simp only [law,div_eq_mul_inv]
  ring

include d hs in
theorem admissible : P.admissible (readout s M) := by
  intro t
  have he : (fun j => readout s M (P.edge j)) =
      (d.law hs).centers (fun b => (d.localTest b).flag) := funext (d.moment hs)
  rw [he]
  exact (d.law hs).centers_mem _ (Table.region _ _ _ _) (fun b _ => (d.localTest b).feasible t)

include d hs in
theorem gap (j : P.Occ) (B : Law.Axis K (V (P.edge j))) (i k : P.Idx j)
    (mark : ∀ b, 0 < p b → b j = B) (hik : i ≤ k)
    (strict : ∃ b, w b j i < w b j k) :
    (readout s M (P.edge j)).ht (B i) < (readout s M (P.edge j)).ht (B k) := by
  have hpos (b : P.Chart) (h : 0 < (d.law hs).mass b) : 0 < p b :=
    (div_pos_iff_of_pos_right hs).mp h
  have ha (b : P.Chart) (h : 0 < (d.law hs).mass b) :
      Sorted ((d.localTest b).flag j) B := mark b (hpos b h) ▸ (d.localTest b).sorted j
  rw [d.moment hs]
  refine (d.law hs).center_gap _ (fun b h => (ha b h).1) i k
    (fun b h => (ha b h).2 hik) ?_
  obtain ⟨b,hb⟩ := strict
  have hp : 0 < p b := by
    obtain ⟨h₁,_⟩ := (d.localTest b).bound j i
    obtain ⟨_,h₂⟩ := (d.localTest b).bound j k
    linarith
  refine ⟨b,div_pos hp hs,?_⟩
  rw [← mark b hp,(d.localTest b).value,(d.localTest b).value]
  exact div_lt_div_of_pos_right hb hp

end Distribution

end Patch

end Holant.Channel.Filtration
