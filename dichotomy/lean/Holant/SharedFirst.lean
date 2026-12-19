import Holant.SharedReturns
import Holant.SharedSpace

/-! The logarithm of a single marginal is a sum of shared directions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}

variable [DecidableEq D] [Nonempty D]

theorem Included.shared_log (h : Included P S U g) (H : Physical S)
    (hn : NormOne g) (hf : ∀ i, (reduced g (Change.Bundle.one K i)).PosDef) (i : I) :
    slot (Change.Bundle.one K i) (supportedLog (reduced g (Change.Bundle.one K i))) g ∈
      Shared.shared (directions (fun j => returns (P j) S (U j)) g) i := by
  rw [← entropy_eq]
  apply Shared.split _ (entropyVector g) _ (entropy_empty g hn) (entropy_opposite g)
  intro j s hj
  let J := Change.Bundle.view K s
  obtain ⟨M,he,_⟩ := h.cut H hn J hj
  exact in_directions J hj (hf j) ⟨M,he⟩ (returns.one (h.gate j))
    (fun _ ha _ hb => returns.mul (h.iso j) ha hb) (h.conditional H J hj)

end Holant.Pauli.Assembly
