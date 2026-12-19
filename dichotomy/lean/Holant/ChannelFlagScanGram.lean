import Holant.ChannelFlagScanNormalize

/-!
# Tracing two normalized copies

A trace can pair only mutually reversed matrix units in the same
classical sector and spectator coordinate. The Schmidt ratios cancel,
giving a positive multiple of each unweighted partial swap.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

open Holant.Pauli
open scoped ComplexOrder MatrixOrder
variable {J : Type} [Fintype J]

open Holant.Pauli.MatchedSpace Holant.Pauli.Center
variable (M : Blocks X Y)

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem clasp_sum (T : J → Op ℂ (X × Y)) (B : Op ℂ (Z × Y)) :
    clasp (∑ i, T i) B = ∑ i, clasp (T i) B := by
  have e (s : Finset J) : clasp (∑ i ∈ s, T i) B = ∑ i ∈ s, clasp (T i) B := by
    induction s using Finset.induction_on with
    | empty => ext; simp [clasp]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,clasp_add,ih]
  exact e _

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem clasp_sum' (A : Op ℂ (X × Y)) (T : J → Op ℂ (Z × Y)) :
    clasp A (∑ i, T i) = ∑ i, clasp A (T i) := by
  have e (s : Finset J) : clasp A (∑ i ∈ s, T i) = ∑ i ∈ s, clasp A (T i) := by
    induction s using Finset.induction_on with
    | empty => ext; simp [clasp]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,clasp_add',ih]
  exact e _

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem clasp_scale (u t : ℂ) (A : Op ℂ (X × Y)) (B : Op ℂ (Z × Y)) :
    clasp (u • A) (t • B) = (u*t) • clasp A B := by
  ext i j
  simp only [clasp,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem component_cross (i j : Fin M.n) (a d : M.A i) (u t : M.A j) (c : M.C i) (b : M.C j)
    (h : (⟨i,d,c⟩ : M.AC) ≠ ⟨j,u,b⟩ ∨ (⟨i,a,c⟩ : M.AC) ≠ ⟨j,t,b⟩) :
    clasp (component M i a d c) (component M j u t b) = 0 := by
  rw [component,component,clasp_scale,clasp_product,Frame.unit_mul]
  split
  · next he =>
    rw [Frame.unit_trace,ite_eq_right (h.resolve_left (not_not.mpr he)),zero_smul,smul_zero]
  rw [Matrix.trace_zero,zero_smul,smul_zero]

omit [DecidableEq X] [DecidableEq Y] in
theorem component_same (i : Fin M.n) (a d : M.A i) (c : M.C i) :
    clasp (component M i a d c) (component M i d a c) =
      ((M.theta i).mass c ^ 2) • (M.shared i a d ⊗ₖ M.shared i d a) := by
  rw [component,component,clasp_scale,clasp_product,Frame.unit_mul,ite_eq_left rfl,
    Frame.unit_trace,ite_eq_left rfl,one_smul]
  apply congrArg (· • _)
  have ha := (M.eta i).coeff_ne_zero a
  have hd := (M.eta i).coeff_ne_zero d
  rw [ratio,ratio]
  field_simp

omit [DecidableEq X] in
theorem component_trace (i : Fin M.n) (a d : M.A i) (c : M.C i) :
    clasp (component M i a d c) (normalized M) =
      ((M.theta i).mass c ^ 2) • (M.shared i a d ⊗ₖ M.shared i d a) := by
  rw [expansion_normalized]
  simp only [clasp_sum']
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [sum_eq_single_of_mem d (mem_univ d)]
    · rw [sum_eq_single_of_mem a (mem_univ a)]
      · rw [sum_eq_single_of_mem c (mem_univ c),component_same]
        exact fun b _ h => component_cross _ _ _ _ _ _ _ _ _ (.inl (by simpa using Ne.symm h))
      intro t _ h
      exact sum_eq_zero fun b _ => component_cross _ _ _ _ _ _ _ _ _
        (.inr (by simp [Ne.symm h]))
    intro u _ h
    exact sum_eq_zero fun t _ => sum_eq_zero fun b _ => component_cross _ _ _ _ _ _ _ _ _
      (.inl (by simp [Ne.symm h]))
  intro j _ h
  exact sum_eq_zero fun u _ => sum_eq_zero fun t _ => sum_eq_zero fun b _ =>
    component_cross _ _ _ _ _ _ _ _ _ (.inl (fun e => h (Sigma.mk.inj e).1.symm))

def measured := ∑ i, Replay.mass M i • partialSwap M i

omit [DecidableEq X] in
theorem clasp_normalized : clasp (normalized M) (normalized M) = measured M := by
  conv_lhs => lhs; rw [expansion_normalized]
  simp only [clasp_sum,component_trace,measured,partialSwap,smul_sum,Replay.mass,sum_smul]

theorem measured_at (h : At v (G.pair H) M.rho)
    (hs : Replay.cut (Good v) M) : At v (G.pair G) (measured M) := by
  rw [← clasp_normalized]
  exact (normalized_at M h hs).clasp (normalized_at M h hs)

end ReplayOp
end Holant.Channel.Filtration