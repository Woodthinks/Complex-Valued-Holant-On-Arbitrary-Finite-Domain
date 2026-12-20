import Holant.ResidueIntrinsicPartner
import Holant.ResidueIntrinsicProjectors

/-! Recover the projective lines of a row from the actual specialized ket. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}


namespace IntrinsicRow
variable {h : Ready f} (E : ∀ i,Entry ν (C i) (h.Free i))

open Observation Bundle Quadratic.Follows
variable {s : Finset I} {j : I} {A : ∀ i,EndAt D K i}
    (R : Coefficients ν f C)

variable (c : h.Circuit j s)

theorem recover (test : Tests E f) {G : ∀ i,Op (D i)} (right : ∀ i,C i * G i = 1) :
    Ready.Recovery h (alphabet E) R.x R.y where
  law := laws E R test
  rigid := fun _ _ pd => full E R test right h pd
  split := fun _ _ dim _ out _ ind => split E R test right h out dim ind
  partner := fun _ _ d a => partner E R d test a

theorem scaled_test {X : Type} [Fintype X] [DecidableEq X]
    {v : X → ℂ} {A : Op X} {z : ℂ} (nz : z ≠ 0)
    (law : Follows v (dualOf v) A) :
    Follows (z • v) (dualOf (z • v)) A := by
  have ident : (1 : Op X)ᴴ * (1 : Op X) = 1 := by rw [Matrix.conjTranspose_one,Matrix.one_mul]
  exact (Quadratic.Follows.transport (M := A) (N := A) (x := z • v) 1 ident nz
    (v := v) (by rw [Matrix.one_mulVec]) (by rw [Matrix.one_mulVec,Matrix.one_mulVec])).2.mpr law

end IntrinsicRow

end Holant.Pauli.Change
