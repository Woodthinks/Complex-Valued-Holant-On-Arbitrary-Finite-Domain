import Holant.ResidueIntrinsicRecovered
import Holant.MachineRegisteredSeedComparison
import Holant.ClassicalCommutator

/-! A statement about the unlabelled row alone. The matrix
coefficients, complex frame and dual are absent from the test. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

structure ExactLines (x : (∀ i,D i) → k) (free : I → Prop)
    (line : ∀ i,Matrix (D i × D i) (D i × D i) k → Prop) (m : ℕ) : Prop where
  faithful : Faithful x free
  invertible : InvertibleLetters x free
  packets : Packets x free m
  words : ∀ i,free i → LineWords x i free
  exact_iff : ∀ i,free i → ∀ P,Projected x i free P ↔ line i P

end Holant.Oracle.Chart.Seed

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

theorem exact_lines (test : Tests E f) {G : ∀ i,Op (D i)} (right : ∀ i,C i * G i = 1)
    {line : ∀ i,Matrix (D i × D i) (D i × D i) K → Prop}
    (mark : ∀ i,h.Free i → ∀ P,
      (∃ j,Seed.projector (((E i).U j).map ν.reduce) (((E i).V j).map ν.reduce) = P) ↔ line i P)
    {m : ℕ} (size : ∀ i,h.Free i → Fintype.card (D i) ^ 2 ≤ m) :
    Seed.ExactLines R.x h.Free line m := by
  have r := recover E R test right
  have count (i) (hi : h.Free i) : Fintype.card (E i).Tag ≤ m :=
    ((E i).basis hi).cardinality.le.trans (size i hi)
  exact ⟨r.faithful_letters,r.units,r.packets count,fun _ hi => r.line_words hi,
    fun i hi P => (r.projected hi P).trans (mark i hi P)⟩

end IntrinsicRow

end Holant.Pauli.Change
