import Holant.ClassicalRouteDetect

/-! The double physical display can be regrouped so that both copies
use the same native primal index. A powered partial trace on this
regrouping tests the true primal trace, even if the trace of the dual
conjugator vanishes in the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {X K : Type}

def regroup (X : Type) : ((X × X) × (X × X)) ≃ ((X × X) × (X × X)) where
  toFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  invFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
  right_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl

def regroupMap (T : MapOn (X × X) K) : MapOn (X × X) K := T.submatrix (regroup X) (regroup X)

variable [Field K] [Fintype X]

omit [Fintype X] in
theorem regroup_conjugation (M N : Matrix X X K) :
    regroupMap (C (C M N) (C N M)) = alongside (C M N) (C M N) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  change (M a e * N h d) * (N g c * M b f) = (M a e * N g c) * (M b f * N h d)
  ring

theorem regroup_reset (P Q : Matrix X X K) :
    regroupMap (Z (C P P) (C Q Q)) = alongside (Z P Q) (Z P Q) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  change (P a c * P b d) * (Q g e * Q h f) * (C Q Q).trace⁻¹ =
    (P a c * Q g e * Q.trace⁻¹) * (P b d * Q h f * Q.trace⁻¹)
  rw [Pauli.Route.trace_Y,pow_two,mul_inv]
  ring

/-- Pure and product maps use the same regrouping of their double
physical displays. -/
inductive Doubled : MapOn X K → MapOn (X × X) K → Prop where
  | pure (M N : Matrix X X K) : Doubled (C M N) (C (C M N) (C N M))
  | reset (P Q : Matrix X X K) : Doubled (Z P Q) (Z (C P P) (C Q Q))

theorem Doubled.powered_trace {A : MapOn X K} {T : MapOn (X × X) K}
    (h : Doubled A T) (m : ℕ) : gate m (regroupMap T) = gate m A ^ 2 := by
  cases h with
  | pure M N => rw [regroup_conjugation,gate_product,pow_two]
  | reset P Q => rw [regroup_reset,gate_product,pow_two]

theorem powered_native_terminal {I J : Type} [Fintype I] [Finite K]
    (A : I → MapOn X K) (T : I → MapOn (X × X) K) (src dst : I → J)
    (P : J → Matrix X X K) (orth : ∀ i j, i ≠ j → P i * P j = 0)
    (step : ∀ i, ∃ M p, Step (P (src i)) (P (dst i)) M (A i) p)
    (display : ∀ i, Doubled (A i) (T i)) :
    ∃ m : ℕ, 0 < m ∧ ∀ i,
      gate m (regroupMap (T i)) ≠ 0 ↔ src i = dst i ∧ partialTrace (A i) ≠ 0 := by
  obtain ⟨m,hm,h⟩ := Pauli.Route.detects A src dst P orth step
  refine ⟨m,hm,fun i => ?_⟩
  rw [(display i).powered_trace,pow_two,mul_ne_zero_iff]
  exact ⟨fun e => (h i).mp e.1,fun e => ⟨(h i).mpr e,(h i).mpr e⟩⟩

variable [DecidableEq X]

def _root_.Holant.Pauli.Route.Coordinates.matrixLift (a : Pauli.Route.Coordinates X K) :
    Pauli.Route.Coordinates (X × X) K :=
  ⟨C a.U a.V,C a.V a.U,
    by rw [C_mul_C,a.uv,Pauli.Route.Coordinates.C_ident],
    by rw [C_mul_C,a.vu,Pauli.Route.Coordinates.C_ident]⟩

def _root_.Holant.Pauli.Route.Coordinates.spinDouble (a : Pauli.Route.Coordinates X K) :
    Pauli.Route.Coordinates (X × X) K :=
  ⟨a.U ⊗ₖ a.U,a.V ⊗ₖ a.V,
    by rw [← Matrix.mul_kronecker_mul,a.uv,Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul,a.vu,Matrix.one_kronecker_one]⟩

theorem regroup_reframe (a : Pauli.Route.Coordinates X K) (T : MapOn (X × X) K) :
    regroupMap (a.matrixLift.reframe a.matrixLift T) = a.spinDouble.reframe a.spinDouble (regroupMap T) := by
  have c (M N : Matrix X X K) : regroupMap (C (C M N) (C N M)) = C (M ⊗ₖ M) (N ⊗ₖ N) := by
    rw [regroup_conjugation]
    ext i j
    simp only [alongside,C,conjugation,Matrix.of_apply,Matrix.kroneckerMap_apply]
    ring
  unfold Pauli.Route.Coordinates.reframe Pauli.Route.Coordinates.direct Pauli.Route.Coordinates.inverse
  change regroupMap (C (C a.U a.V) (C a.V a.U) * T * C (C a.V a.U) (C a.U a.V)) =
    C (a.U ⊗ₖ a.U) (a.V ⊗ₖ a.V) * regroupMap T * C (a.V ⊗ₖ a.V) (a.U ⊗ₖ a.U)
  unfold regroupMap
  rw [← Matrix.submatrix_mul_equiv _ _ (regroup X) (regroup X) (regroup X),
    ← Matrix.submatrix_mul_equiv _ _ (regroup X) (regroup X) (regroup X)]
  change regroupMap (C (C a.U a.V) (C a.V a.U)) * regroupMap T *
    regroupMap (C (C a.V a.U) (C a.U a.V)) = _
  rw [c,c]
  rfl

theorem regroup_gate_reframe (a : Pauli.Route.Coordinates X K) (T : MapOn (X × X) K) (m : ℕ) :
    gate m (regroupMap (a.matrixLift.reframe a.matrixLift T)) = gate m (regroupMap T) := by
  rw [regroup_reframe,Pauli.Route.Coordinates.moment]

theorem native_moment_map {O : Type} [CommRing O] (f : O →+* K) (m : ℕ) (T : MapOn (X × X) O) :
    f (Pauli.Route.moment m (regroupMap T)) = gate m (regroupMap (T.map f)) :=
  Pauli.Route.moment_map f m (regroupMap T)

end Holant.Oracle.Chart.Transfer
