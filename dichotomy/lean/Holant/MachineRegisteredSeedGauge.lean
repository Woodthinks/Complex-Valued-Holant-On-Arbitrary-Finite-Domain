import Holant.MachineRegisteredSeedProjected
import Holant.MachineRegisteredSeedLines
import Holant.MachineTerminalJointFrame

/-! Coordinate changes for intrinsic seed tests, allowing unused
one-dimensional positions anywhere in the numerical alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

abbrev Faithful (x : (∀ i,D i) → Ω) (free : I → Prop) : Prop :=
  ∀ j,free j → ∀ A : Matrix (D j) (D j) Ω,
    Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) Ω)) j A) *ᵥ x = 0 → A = 0

abbrev InvertibleLetters (x : (∀ i,D i) → Ω) (free : I → Prop) : Prop :=
  ∀ i,free i → ∀ A,Detected x i free A → ∃ R : Matrix (D i) (D i) Ω,R * A = 1

abbrev Packets (x : (∀ i,D i) → Ω) (free : I → Prop) (m : ℕ) : Prop :=
  ∀ i,free i → ∃ (A : Type) (_ : Fintype A),Fintype.card A ≤ m ∧
    ∃ P : A → Matrix (D i × D i) (D i × D i) Ω,
      ∀ M,Projected x i free M ↔ ∃ a,P a = M

structure Gauge (x : (∀ i,D i) → Ω) (y : (∀ k,E k) → Ω)
    (free : I → Prop) (valid : L → Prop) (number : I ↪ L)
    (letter : ∀ i,D i ≃ E (number i)) (word : (∀ i,D i) ≃ (∀ k,E k))
    (U V : ∀ k,Matrix (E k) (E k) Ω) : Prop where
  coords : ∀ z i,word z (number i) = letter i (z i)
  padding : ∀ k,(∀ i,number i ≠ k) → Subsingleton (E k)
  matchFree : ∀ i,free i ↔ valid (number i)
  inverse : ∀ k,U k * V k = 1 ∧ V k * U k = 1
  shifted : ∃ c : Ω,c ≠ 0 ∧ y = c • (Weyl.kron U *ᵥ (fun z => x (word.symm z)))

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

def letterMap (_h : Gauge x y free valid number letter word U V) (i : I)
    (A : Matrix (D i) (D i) Ω) : Matrix (E (number i)) (E (number i)) Ω :=
  U (number i) * A.submatrix (letter i).symm (letter i).symm * V (number i)

def letterPull (_h : Gauge x y free valid number letter word U V) (i : I)
    (B : Matrix (E (number i)) (E (number i)) Ω) : Matrix (D i) (D i) Ω :=
  (V (number i) * B * U (number i)).submatrix (letter i) (letter i)

def lineMap (_h : Gauge x y free valid number letter word U V) (i : I)
    (P : Matrix (D i × D i) (D i × D i) Ω) :
    Matrix (E (number i) × E (number i)) (E (number i) × E (number i)) Ω :=
  let e := (letter i).symm.prodCongr (letter i).symm
  stack (U (number i)) (V (number i)) * P.submatrix e e * stack (V (number i)) (U (number i))

end Gauge
end Holant.Oracle.Chart.Seed
