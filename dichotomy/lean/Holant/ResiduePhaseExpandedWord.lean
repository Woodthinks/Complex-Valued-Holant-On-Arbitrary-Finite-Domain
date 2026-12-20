import Holant.MachineTerminalExpandGauge

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] {A : I → Type} {B : J → Type}
  [∀ i,Fintype (A i)] [∀ j,Fintype (B j)]
  (number : I ↪ J) (letter : ∀ i,A i ≃ B (number i))

variable (word : (∀ i,A i) ≃ (∀ j,B j))
  (coordinates : ∀ x i,word x (number i) = letter i (x i))
  (padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (B j))

include coordinates padding in
theorem expandedGauge_scaled (H : ∀ i,Matrix (A i) (A i) K)
    (c : K) (f : (∀ i,A i) → K) (g : (∀ j,B j) → K)
    (h : (fun x => g (word x)) = c • (kron H *ᵥ f)) :
    g = c • (kron (expandedGauge number letter H) *ᵥ (fun y => f (word.symm y))) := by
  rw [expandedGauge_mulVec number letter word coordinates padding H f]
  funext y
  simpa only [Equiv.apply_symm_apply,Pi.smul_apply] using congrFun h (word.symm y)

end Holant.Oracle.Chart.Weyl
