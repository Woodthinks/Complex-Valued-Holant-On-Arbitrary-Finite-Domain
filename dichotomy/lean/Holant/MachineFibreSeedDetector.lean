import Holant.MachineWeylTensor

/-! Product transports are checked on the numerical ket in the chosen local coordinates.
A minimal set is chosen among the free positions away from the distinguished slot. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Seed
open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  (f : (∀ i,D i) → K) (j : I)

def Transported (S : Finset I) (A : Matrix (D j) (D j) K) : Prop :=
  A ≠ 0 ∧ ∃ B : ∀ i,Matrix (D i) (D i) K,
    (∀ i,i ∉ S → B i = 1) ∧
    Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) K)) j A) *ᵥ f =
      Weyl.kron B *ᵥ f

def Admits (S : Finset I) : Prop :=
  ∃ A : Matrix (D j) (D j) K,Transported f j S A ∧ ∀ c : K,A ≠ c • (1 : Matrix (D j) (D j) K)

def Minimal (free : I → Prop) (S : Finset I) : Prop :=
  (∀ i,i ∈ S → i ≠ j ∧ free i) ∧ Admits f j S ∧ ∀ T : Finset I,T ⊂ S → ¬ Admits f j T

def Detected (free : I → Prop) (A : Matrix (D j) (D j) K) : Prop :=
  A ≠ 0 ∧ (Fintype.card (D j) = 1 ∨ ∃ S : Finset I,Minimal f j free S ∧ Transported f j S A)

def projector {E : Type} [Fintype E] (A R : Matrix E E K) : Matrix (E × E) (E × E) K :=
  Matrix.of fun a b => (Fintype.card E : K)⁻¹ * A a.1 a.2 * R b.2 b.1

def Projected (free : I → Prop) (P : Matrix (D j × D j) (D j × D j) K) : Prop :=
  ∃ A R : Matrix (D j) (D j) K,Detected f j free A ∧ R * A = 1 ∧ P = projector A R

end Holant.Oracle.Chart.Seed
