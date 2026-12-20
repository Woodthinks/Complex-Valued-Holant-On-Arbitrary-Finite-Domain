import Holant.ResidueIntrinsicTransport
import Holant.ResidueIntrinsicIndependence
import Holant.MachineRegisteredNormalized

/-! Full support and the eigenvector test force the uniform trace
functional on every product word supported on a proper part of a circuit. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

open Oracle.Chart.Intrinsic

variable {G : s → Type} [∀ t,Fintype (G t)] [∀ t,AddCommGroup (G t)]
  (T : ∀ t : s,Projective (D t) (G t)) (M N : Op (D j))

open Quadratic Quadratic.Follows

variable {f} {h : Ready f}

omit [(i : I) → DecidableEq (D i)] in
theorem dual_of_ready (h : Ready f) : dualOf f = star f := by
  have eq : star f ⬝ᵥ f = 1 := by
    rw [dotProduct_comm]
    exact h.normalized
  rw [dualOf,eq,inv_one,one_smul]

theorem transport_of_follows (c : h.Circuit j s) (cancel : M * N = 1)
    (testWord : ∀ b,Follows f (dualOf f) (kron (tagged T N b))) :
    ∃ b,Related (k := ℂ) (kron (isolated M) *ᵥ f) (kron (placed T b) *ᵥ f) := by
  apply transport T M N c cancel
  intro b nz
  have law := testWord b
  rw [dual_of_ready h] at law
  exact ⟨_,nz,law nz⟩

theorem zero_at_full (full : (reduced f (view D s)).PosDef)
    (testWord : Follows f (star f) (kron (select P s)))
    (zero : ∃ i : s,Matrix.trace (P i) = 0) :
    star f ⬝ᵥ (kron (select P s) *ᵥ f) = 0 := by
  by_contra nz
  have op := eigen_word f P full (testWord nz)
  have tr := congrArg Matrix.trace op
  rw [Projective.trace_all,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at tr
  obtain ⟨i,hi⟩ := zero
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi] at tr
  exact (mul_ne_zero nz (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) tr.symm

end Holant.Pauli.Change.Observation
