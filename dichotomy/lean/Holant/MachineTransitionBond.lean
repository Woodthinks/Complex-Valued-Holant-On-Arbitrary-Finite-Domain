import Holant.MachineTransitionPrimalSource
import Holant.ClassicalPair

/-! A physical bond determines the column factorization used by the
arithmetic visit reader. The factorization survives specialization when
the computed primal branch is live. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Pauli.Change.Paired
open Matrix Bundle Oracle.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j)

abbrev complement := Slice D ({i,j}ᶜ : Finset I)

def coefficient := Q.W.submatrix (Equiv.refl _) Q.align

def pairCoordinates (a b : D i) (z : complement (D := D) (i := i) (j := j)) : Config D :=
  (((one D j).add i (by simpa using Q.distinct)).split (view D {i,j}ᶜ) rfl).symm ((a,Q.align b),z)

def primalPair : Matrix (D i × D i) (complement (D := D) (i := i) (j := j)) ℂ :=
  Matrix.of fun a z => f (Q.pairCoordinates a.1 a.2 z)

theorem primalPair_factor (a b : D i) (z : complement (D := D) (i := i) (j := j)) :
    Q.primalPair (a,b) z = Q.coefficient a b * Q.v z := by
  let A := (one D j).add i (by simpa using Q.distinct)
  let B := view D ({i,j}ᶜ)
  let w := Q.pairCoordinates a b z
  obtain ⟨hA,hB⟩ := A.read_split B rfl (a,Q.align b) z
  change (w i,w j) = _ at hA
  change B.read w = z at hB
  change f w = Q.W a (Q.align b) * Q.v z
  rw [Q.value,(Prod.mk.inj hA).1,(Prod.mk.inj hA).2,hB]

theorem primal_columns : Columns Q.primalPair Q.coefficient := by
  refine ⟨Q.v,?_,fun z => Matrix.ext fun i j => (Q.primalPair_factor i j z).trans (mul_comm _ _)⟩
  by_contra! h
  exact Q.mass (by simp [h])

theorem primal_inverse : ∃ N : Matrix (D i) (D i) ℂ,
    ClassicalSum.Cycle.Transition.Pure 1 1 Q.coefficient N := by
  obtain ⟨U,hU⟩ := Q.inv
  refine ⟨U.inv,?_,?_,Matrix.one_mul _,Matrix.one_mul _⟩
  · rw [coefficient,← hU]
    exact U.val_inv
  · rw [coefficient,← hU]
    exact U.inv_val

end Holant.Pauli.Change.Paired

namespace Holant.Oracle.Transfer
open Matrix

variable {A B R K : Type} [CommRing R] [Field K]

theorem columns_reduce (φ : R →+* ℂ) (injective : Function.Injective φ) (ρ : R →+* K)
    {F : Matrix (A × A) B R} {M : Matrix A A R}
    (w : B → R) (h : ∀ a b z, φ (F (a,b) z) = φ (M a b) * φ (w z))
    (live : F.map ρ ≠ 0) : Columns (F.map ρ) (M.map ρ) := by
  have eq (a b z) : F (a,b) z = M a b * w z := injective ((h a b z).trans (map_mul ..).symm)
  have red (a b z) : (F.map ρ) (a,b) z = ρ (w z) * (M.map ρ) a b := by
    change ρ (F (a,b) z) = _
    rw [eq,map_mul,mul_comm]
    rfl
  refine ⟨fun z => ρ (w z),?_,fun z => Matrix.ext fun i j => red i j z⟩
  by_contra! hz
  apply live
  apply Matrix.ext
  rintro ⟨i,j⟩ b
  rw [red,hz,zero_mul,Matrix.zero_apply]

end Holant.Oracle.Transfer
