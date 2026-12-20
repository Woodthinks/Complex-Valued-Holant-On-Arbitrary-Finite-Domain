import Holant.MachineTerminalJointGaugeAction

/-! Canonical slot projectors are unchanged by any product of
independent reciprocal changes of slot coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]
  {Q R : Matrix (D × D) (D × D) K}

/-- A trace-self-adjoint idempotent is determined by its fixed space,
including over finite fields. -/
theorem AlgebraProjection.eq_of_fixed (hq : AlgebraProjection Q) (hr : AlgebraProjection R)
    (same : ∀ X : Matrix D D K,project Q X = X ↔ project R X = X) : Q = R := by
  have qr (X : Matrix D D K) : project Q (project R X) = project R X :=
    (same _).mpr (hr.idempotent X)
  have rq (X : Matrix D D K) : project R (project Q X) = project Q X :=
    (same _).mp (hq.idempotent X)
  have paired (X Y : Matrix D D K) :
      (project Q X * Y).trace = (project R X * Y).trace := by
    calc
      _ = (X * project Q Y).trace := hq.trace X Y
      _ = (project R X * project Q Y).trace := by
        rw [hr.trace X (project Q Y),rq]
      _ = (project R X * Y).trace := by
        have h := hq.trace (project R X) Y
        rw [qr] at h
        exact h.symm
  ext ⟨a,b⟩ ⟨c,d⟩
  have h := paired (Matrix.single c d 1) (Matrix.single b a 1)
  rw [project_single,project_single] at h
  simpa [Matrix.trace_mul_single,projectionEntry] using h

variable {I : Type} [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

omit [∀ (i : I), Nonempty (A i)] in
/-- Product gauges change each slot matrix by an inner automorphism;
the canonical trace projection therefore stays the same. -/
theorem canonicalSlot_product_invariant (X Z : ∀ i,Matrix (A i) (A i) K)
    (xz : ∀ i,X i * Z i = 1) (zx : ∀ i,Z i * X i = 1)
    (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0) (i : I) :
    stack (kron X) (kron Z) * canonicalSlot (A:=A) (K:=K) i *
      stack (kron Z) (kron X) = canonicalSlot (A:=A) (K:=K) i := by
  let U := kron X
  let V := kron Z
  have uv : U * V = 1 := by
    unfold U V
    rw [kron_mul]
    simp only [xz,kron_one]
  have vu : V * U = 1 := by
    unfold U V
    rw [kron_mul]
    simp only [zx,kron_one]
  let Q := canonicalSlot (A:=A) (K:=K) i
  let R := stack U V * Q * stack V U
  have qAlg : AlgebraProjection Q := canonicalSlot_algebra i unit
  have rAlg : AlgebraProjection R := qAlg.conjugate U V uv vu
  have fixedQ (M : Matrix (Word A) (Word A) K) :
      project Q M = M ↔ ∃ N, M = slotMatrix i N := by
    have h := canonical_locus (A:=A) (K:=K) unit i M
    rw [← flat_project] at h
    refine Iff.trans ?_ h
    exact ⟨fun eq => congrArg flat eq,fun eq => Matrix.ext fun a b => congrFun eq (a,b)⟩
  have stable (M : Matrix (A i) (A i) K) :
      project R (slotMatrix i M) = slotMatrix i M := by
    rw [show R = stack U V * Q * stack V U from rfl,project_frame]
    rw [show V * slotMatrix i M * U = slotMatrix i (Z i * M * X i) from
      kron_slot_conjugate Z X zx i M]
    rw [(fixedQ _).mpr ⟨_,rfl⟩]
    rw [show U * slotMatrix i (Z i * M * X i) * V =
      slotMatrix i (X i * (Z i * M * X i) * Z i) from
      kron_slot_conjugate X Z xz i _]
    simp only [Matrix.mul_assoc]
    rw [xz i,Matrix.mul_one,← Matrix.mul_assoc,xz i,Matrix.one_mul]
  have same (M : Matrix (Word A) (Word A) K) : project Q M = M ↔ project R M = M := by
    constructor
    · intro h
      obtain ⟨N,rfl⟩ := (fixedQ M).mp h
      exact stable N
    · intro h
      have fixedInner := qAlg.idempotent (V * M * U)
      obtain ⟨N,hN⟩ := (fixedQ _).mp fixedInner
      have expr : M = U * slotMatrix i N * V := by
        rw [← h,show R = stack U V * Q * stack V U from rfl,project_frame,hN]
      rw [expr,show U * slotMatrix i N * V = slotMatrix i (X i * N * Z i) from
        kron_slot_conjugate X Z xz i N]
      exact (fixedQ _).mpr ⟨_,rfl⟩
  exact (qAlg.eq_of_fixed rAlg same).symm

end Holant.Oracle.Chart.JointFrame
