import Holant.ClassicalRouteFrame
import Holant.MachineScanSignal
import Holant.ChannelFlagGaussUnits
import Holant.MachineRouteCarrierTrace

/-! A closed product on a matrix carrier tests both the primal trace
and the reverse dual trace. Integral conjugate trace lifts protected
by the finite exclusions have the same zero test after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle
open ClassicalSum.Cycle.Transition
open scoped Classical

variable {K X : Type} [Field K] [Fintype X]

theorem trace_conjugation (M N : Matrix X X K) : (C M N).trace = M.trace * N.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,C,conjugation,
    Matrix.of_apply,Finset.sum_mul_sum]

variable [DecidableEq X]

theorem conjugation_list_prod (l : List (Matrix X X K × Matrix X X K)) :
    (l.map (fun t => C t.1 t.2)).prod = C (l.map Prod.fst).prod (l.reverse.map Prod.snd).prod := by
  induction l with
  | nil => exact (Pauli.Route.Coordinates.C_ident (X := X) (K := K)).symm
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.prod_append,List.prod_nil,mul_one]
    rw [ih,C_mul_C]

theorem adjoint_list_trace (l : List (Matrix X X K × Matrix X X K)) :
    (l.map (fun t => C t.1 t.2)).prod.trace =
      (l.map Prod.fst).prod.trace * (l.reverse.map Prod.snd).prod.trace := by
  rw [conjugation_list_prod,trace_conjugation]

variable {π : Descent.Place K} {z : ℂ} {u : K} {E : Set ℂ}

theorem Scalar.nonzero_of_avoids (h : Scalar π z u) (avoid : π.Avoids E) (hz : z ∈ E) :
    u ≠ 0 ↔ z ≠ 0 := by
  refine ⟨h.source_ne,fun nz => ?_⟩
  obtain ⟨a,rfl,rfl⟩ := h
  exact (π.unit_iff a).mpr (avoid _ hz nz)

private theorem adjoint_product_lifts (l : List (Matrix X X ℂ × Matrix X X K × Matrix X X K))
    (forward : ∀ a ∈ l, Along π a.1 a.2.1) (backward : ∀ a ∈ l, Along π a.1ᴴ a.2.2) :
    Along π (l.map Prod.fst).prod (l.map (fun a => a.2.1)).prod ∧
      Along π (l.map Prod.fst).prodᴴ (l.reverse.map (fun a => a.2.2)).prod := by
  induction l with
  | nil =>
    have one : Along π (1 : Matrix X X ℂ) (1 : Matrix X X K) :=
      ⟨1,by simp,by simp⟩
    simpa only [List.map_nil,List.prod_nil,List.reverse_nil,Matrix.conjTranspose_one] using And.intro one one
  | cons a l ih =>
    obtain ⟨p,q⟩ := ih (fun b hb => forward b (List.mem_cons_of_mem _ hb))
      (fun b hb => backward b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.prod_cons,Matrix.conjTranspose_mul,List.reverse_cons,
      List.map_append,List.map_nil,List.prod_append,List.prod_nil,mul_one]
    exact ⟨(forward a List.mem_cons_self).mul p, q.mul (backward a List.mem_cons_self)⟩

theorem trace_lifts_of_adjoint_steps {r : ℕ} (C : Fin r → Matrix X X ℂ) (M N : Fin r → Matrix X X K)
    (forward : ∀ i, Along π (C i) (M i)) (backward : ∀ i, Along π (C i)ᴴ (N i)) :
    Scalar π (List.ofFn C).prod.trace (List.ofFn M).prod.trace ∧
      Scalar π (star (List.ofFn C).prod.trace) (List.ofFn N).reverse.prod.trace := by
  let l := List.ofFn (fun i => (C i,M i,N i))
  obtain ⟨p,q⟩ := adjoint_product_lifts (π := π) l
    (fun a ha => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact forward i)
    (fun a ha => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact backward i)
  exact ⟨by simpa only [l,List.map_ofFn,Function.comp_def] using p.trace_pair,
    by simpa only [l,List.map_reverse,List.map_ofFn,Function.comp_def,Matrix.trace_conjTranspose]
      using q.trace_pair⟩

theorem adjoint_trace_nonzero (l : List (Matrix X X K × Matrix X X K))
    (primal : Scalar π z (l.map Prod.fst).prod.trace)
    (dual : Scalar π (star z) (l.reverse.map Prod.snd).prod.trace)
    (avoid : π.Avoids E) (hz : z ∈ E) (hdual : star z ∈ E) :
    (l.map (fun t => C t.1 t.2)).prod.trace ≠ 0 ↔ (l.map Prod.fst).prod.trace ≠ 0 := by
  rw [adjoint_list_trace,mul_ne_zero_iff]
  refine ⟨And.left,fun h => ⟨h,(dual.nonzero_of_avoids avoid hdual).mpr ?_⟩⟩
  exact star_ne_zero.mpr ((primal.nonzero_of_avoids avoid hz).mp h)

theorem projective_adjoint_carrier_nonzero {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}
    (P M N : Fin (n+1) → Matrix X X K) (T : Fin (n+1) → Matrix Y Y K)
    (U : Fin (n+1) → Matrix Y (X × X) K) (V : Fin (n+1) → Matrix (X × X) Y K)
    (pair : ∀ i, Pure (P i) (P (finRotate _ i)) (M i) (N i))
    (reciprocal : ∀ i, V i * U i = C (P i) (P i))
    (fit : ∀ i, ∃ c : K, c ≠ 0 ∧ T i = c • (U i * C (M i) (N i) * V (finRotate _ i)))
    (primal : Scalar π z (List.ofFn M).prod.trace)
    (dual : Scalar π (star z) (List.ofFn N).reverse.prod.trace)
    (avoid : π.Avoids E) (hz : z ∈ E) (hdual : star z ∈ E) :
    (List.ofFn T).prod.trace ≠ 0 ↔ (List.ofFn M).prod.trace ≠ 0 := by
  have support (i : Fin (n+1)) : V i * U i * C (M i) (N i) = C (M i) (N i) := by
    rw [reciprocal,C_mul_C,(pair i).onP,(pair i).onP']
  refine (Oracle.Transfer.projective_framed_cycle_nonzero _ U V T support fit).trans ?_
  simpa only [List.map_reverse,List.map_ofFn,Function.comp_def] using
    (adjoint_trace_nonzero (List.ofFn fun i => (M i,N i))
      (by simpa only [List.map_ofFn,Function.comp_def] using primal)
      (by simpa only [List.map_reverse,List.map_ofFn,Function.comp_def] using dual) avoid hz hdual)

end Holant.Oracle.Chart.Transfer
