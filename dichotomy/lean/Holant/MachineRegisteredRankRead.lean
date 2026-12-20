import Holant.MachineTraceRead
import Holant.MachineScanSignal
import Holant.ResidueIdempotent
import Holant.MachineDivision

/-! A bounded physical support rank can be tested from the trace of its
readable specialization at the same place. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Channel Descent Oracle.Chart.Transfer
open scoped Classical MatrixOrder ComplexOrder

theorem support_rank {A : Type} [Fintype A] [DecidableEq A]
    {R : Channel.Op A} (positive : R.PosSemidef) :
    (powerAt positive 0).rank = R.rank := by
  have support := powerAt_support positive
  have inverse : powerAt positive 0 = powerAt positive (-1) * R := by
    calc
      _ = powerAt positive (-1) * powerAt positive 1 := by
        rw [powerAt_mul,neg_add_cancel]
      _ = _ := by rw [powerAt_one]
  apply le_antisymm
  · rw [inverse]
    exact Matrix.rank_mul_le_right _ _
  · calc
      R.rank = (powerAt positive 0 * R).rank := congrArg Matrix.rank support.fixed.symm
      _ ≤ _ := Matrix.rank_mul_le_left _ _

variable {A X : Type} [Fintype A] [DecidableEq A] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x)) {p : X → ℕ} [∀ x,CharP (L x) (p x)]
  (physical : X → Channel.Op A) (numerical : ∀ x,Matrix A A (K x))
  (square : ∀ x,physical x * physical x = physical x)
  (along : ∀ x,Along (place x) (physical x)
    ((algebraMap (K x) (L x)).mapMatrix (numerical x)))
  (large : ∀ x,Fintype.card A < p x)

include ops square along large in
theorem physical_rank_eq_read (read : MatRead enc e numerical)
    (n : X → ℕ) (count : Counts enc n) (bound : ∀ x,n x ≤ Fintype.card A) :
    Tests enc (fun x => (physical x).rank = n x) := by
  apply ((MatRead.trace ops read).eq (ops.nat count)).iff
  intro x
  have trace := (along x).trace_pair
  rw [idempotent_trace (physical x) (square x)] at trace
  have traceEq : Matrix.trace ((numerical x).map (algebraMap (K x) (L x))) =
      ((physical x).rank : L x) := trace.number
  constructor
  · intro equality
    have mapped := congrArg (algebraMap (K x) (L x)) equality
    rw [AddMonoidHom.map_trace,traceEq,map_natCast] at mapped
    have mod := (CharP.cast_eq_iff_mod_eq (L x) (p x)).mp mapped
    rwa [Nat.mod_eq_of_lt ((Matrix.rank_le_card_width (physical x)).trans_lt (large x)),
      Nat.mod_eq_of_lt ((bound x).trans_lt (large x))] at mod
  · intro equality
    apply (algebraMap (K x) (L x)).injective
    rw [AddMonoidHom.map_trace,traceEq,equality,map_natCast]

include ops square along large in
/-- Enumerating the bounded trace tests yields the physical rank as a
unary count, ready for the prefix arithmetic. -/
theorem physical_rank_count_read (read : MatRead enc e numerical) :
    Counts enc (fun x => (physical x).rank) := by
  let rankIndex (x : X) : Fin (Fintype.card A + 1) :=
    ⟨(physical x).rank,Nat.lt_succ_of_le (Matrix.rank_le_card_width _)⟩
  have known : Tests enc rankIndex := by
    apply Known.finite
    intro k
    have h := physical_rank_eq_read ops place physical numerical square along large read
      (fun _ => k.val) (.const enc k.val)
      (fun _ => Nat.le_of_lt_succ k.isLt)
    exact h.iff fun x => by
      change (rankIndex x).val = k.val ↔ rankIndex x = k
      exact Fin.ext_iff.symm
  exact known.number Fin.val

include ops large in
/-- The same count reader applies to the rank of a positive marginal
when the numerical matrix reads its support projection. -/
theorem marginal_rank_count_read (marginal : X → Channel.Op A)
    (positive : ∀ x,(marginal x).PosSemidef)
    (supportAlong : ∀ x,Along (place x) (powerAt (positive x) 0)
      ((algebraMap (K x) (L x)).mapMatrix (numerical x)))
    (read : MatRead enc e numerical) : Counts enc (fun x => (marginal x).rank) := by
  have idempotent (x : X) : powerAt (positive x) 0 * powerAt (positive x) 0 =
      powerAt (positive x) 0 := by rw [powerAt_mul,zero_add]
  have count := physical_rank_count_read ops place (fun x => powerAt (positive x) 0)
    numerical idempotent supportAlong large read
  exact count.cong (fun x => support_rank (positive x))

end Holant.Oracle.Chart.RegisteredArithmetic
