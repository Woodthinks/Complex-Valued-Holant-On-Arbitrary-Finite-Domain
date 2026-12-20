import Holant.MachineFibreLineAction
import Holant.ClassicalRouteSpinComparison

/-! Contravariant action of a stored physical transition on an ambient
projector. Changing spin coordinates at either end commutes with this action. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Chart Chart.Transfer Pauli.Route
open scoped Classical

section Ambient
variable {X R S : Type} [Fintype X] [CommRing R] [CommRing S]

def linePush (T : Matrix (X × X) (X × X) R) (P : Matrix X X R) : Matrix X X R :=
  Matrix.of fun i j => ∑ v : X × X,T (v.2,v.1) (j,i) * P v.1 v.2

theorem linePush_map (φ : R →+* S) (T : Matrix (X × X) (X × X) R) (P : Matrix X X R) :
    (linePush T P).map φ = linePush (T.map φ) (P.map φ) := by
  ext i j
  simp only [linePush,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul]

end Ambient
variable {X K L : Type} [Fintype X] [Field K] [Field L]

theorem linePush_along {ν : Descent.Place L} {T : MapOn X ℂ}
    {P : Matrix X X ℂ} {T' : MapOn X L} {P' : Matrix X X L}
    (h : Along ν T T') (g : Along ν P P') :
    Along ν (linePush T P) (linePush T' P') := by
  obtain ⟨A,rfl,rfl⟩ := h
  obtain ⟨B,rfl,rfl⟩ := g
  exact ⟨linePush A B,linePush_map _ A B,linePush_map _ A B⟩

theorem linePush_C (M N P : Matrix X X K) :
    linePush (C M N) P = N * P * M := by
  ext i j
  simp only [linePush,C,conjugation,Matrix.of_apply,Fintype.sum_prod_type,
    Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ac_rfl

theorem linePush_mul (A B : MapOn X K) (P : Matrix X X K) :
    linePush (A * B) P = linePush B (linePush A P) := by
  ext i j
  change (backwards (A * B) *ᵥ fun t => P t.1 t.2) (i,j) =
    (backwards B *ᵥ (backwards A *ᵥ fun t => P t.1 t.2)) (i,j)
  rw [backwards_mul,Matrix.mulVec_mulVec]

theorem linePush_reframe [DecidableEq X] (a b : Coordinates X K) (T : MapOn X K) (P : Matrix X X K) :
    linePush (a.reframe b T) (a.U * P * a.V) = b.U * linePush T P * b.V := by
  rw [Coordinates.reframe,linePush_mul,linePush_mul,Coordinates.direct,Coordinates.inverse,
    linePush_C,linePush_C,← Matrix.mul_assoc a.V,← Matrix.mul_assoc a.V,a.vu,
    Matrix.one_mul,Matrix.mul_assoc P,a.vu,Matrix.mul_one]

theorem linePush_numbered {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (e : Fin n ≃ D × D) (B : Box n K) (P : Relay.Label D K) :
    linePush (unnumberTransfer e B) P = (reverseAction B (P.submatrix e e)).submatrix e.symm e.symm := by
  ext i j
  simp only [linePush,unnumberTransfer,reverseAction,Matrix.submatrix_apply,Matrix.of_apply,
    Equiv.prodCongr_apply]
  refine Fintype.sum_equiv (e.symm.prodCongr e.symm) _ _ ?_
  intro t
  simp only [Equiv.prodCongr_apply,Prod.map,Equiv.apply_symm_apply]

end Holant.Oracle.Transfer
