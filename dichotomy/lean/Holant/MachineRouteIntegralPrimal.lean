import Holant.MachineRouteAdjointTrace
import Holant.ChannelFlagIntegralPaths

/-! Pivot choices only determine a pure primal and its dual up to
scalars. Integral normalized representatives of those two lines give
the same residue lines, so the bounded cycle palette applies to the
coefficients read by the numerical route. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Link

open Matrix Descent Oracle.Chart.Transfer
open scoped Classical

variable {K X Y : Type} [Field K] {π : Place K}
  {A A' : Matrix X Y ℂ} {B B' : Matrix X Y K}

theorem Reads.projective_of_lift (h : Reads π.A.subtype π.reduce A B)
    (lift : Along π A' B') (source : ∃ c : ℂ, A' = c • A)
    (live : B ≠ 0) (live' : B' ≠ 0) : ∃ c : K, c ≠ 0 ∧ B = c • B' := by
  obtain ⟨a,ha⟩ := source
  obtain ⟨T,hT,hB'⟩ := lift
  have ref : Reads π.A.subtype π.reduce A' B' := ⟨T,1,by rw [one_smul]; exact hT,hB'⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, B' i j ≠ 0 := by
    by_contra! zero
    exact live' (Matrix.ext zero)
  let c := B i j / B' i j
  have eq : B = c • B' := by
    ext x y
    change B x y = B i j / B' i j * B' x y
    rw [div_mul_eq_mul_div,eq_div_iff hij]
    exact h.minor Subtype.val_injective ref (one_smul ℂ A).symm ha x i y j
  refine ⟨c,fun zero => live ?_,eq⟩
  rw [eq,zero,zero_smul]

end Holant.Channel.Filtration.Link

namespace Holant.Oracle.Chart.Transfer

open Matrix Descent ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open Channel.Filtration.Link
open scoped Classical

variable {K X : Type} [Field K]

theorem conjugation_of_projective {M N M' N' : Matrix X X K}
    (primal : ∃ c : K, c ≠ 0 ∧ M' = c • M) (dual : ∃ c : K, c ≠ 0 ∧ N' = c • N) :
    ∃ c : K, c ≠ 0 ∧ C M' N' = c • C M N := by
  obtain ⟨a,ha,rfl⟩ := primal
  obtain ⟨b,hb,rfl⟩ := dual
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  ext i j
  change (a * M i.1 j.1) * (b * N j.2 i.2) = (a*b) * (M i.1 j.1 * N j.2 i.2)
  exact mul_mul_mul_comm _ _ _ _

variable [Fintype X] [DecidableEq X] {π : Place K} {r : ℕ}

theorem protected_adjoint_trace_of_reads (H : Fin r → Matrix X X ℂ)
    (A B M N : Fin r → Matrix X X K)
    (primal : ∀ i, Reads π.A.subtype π.reduce (H i) (A i))
    (dual : ∀ i, Reads π.A.subtype π.reduce (H i)ᴴ (B i))
    (normalize : ∀ i, Along π (H i) (M i))
    (normalize_dual : ∀ i, Along π (H i)ᴴ (N i))
    (live : ∀ i, A i ≠ 0 ∧ B i ≠ 0 ∧ M i ≠ 0 ∧ N i ≠ 0)
    {E : Set ℂ} (avoid : π.Avoids E) (hz : (List.ofFn H).prod.trace ∈ E)
    (hdual : star (List.ofFn H).prod.trace ∈ E) :
    (List.ofFn fun i => C (A i) (B i)).prod.trace ≠ 0 ↔ (List.ofFn A).prod.trace ≠ 0 := by
  have left (i : Fin r) : ∃ c : K, c ≠ 0 ∧ A i = c • M i :=
    (primal i).projective_of_lift (normalize i) ⟨1,(one_smul ℂ _).symm⟩ (live i).1 (live i).2.2.1
  have right (i : Fin r) : ∃ c : K, c ≠ 0 ∧ B i = c • N i :=
    (dual i).projective_of_lift (normalize_dual i) ⟨1,(one_smul ℂ _).symm⟩ (live i).2.1 (live i).2.2.2
  rw [Oracle.Transfer.trace_of_projective_steps _ _ (fun i => conjugation_of_projective (left i) (right i)),
    Oracle.Transfer.trace_of_projective_steps M A left]
  obtain ⟨p,q⟩ := trace_lifts_of_adjoint_steps H M N normalize normalize_dual
  simpa only [List.map_reverse,List.map_ofFn,Function.comp_def] using
    (adjoint_trace_nonzero (List.ofFn fun i => (M i,N i))
      (by simpa only [List.map_ofFn,Function.comp_def] using p)
      (by simpa only [List.map_reverse,List.map_ofFn,Function.comp_def] using q) avoid hz hdual)

end Holant.Oracle.Chart.Transfer
