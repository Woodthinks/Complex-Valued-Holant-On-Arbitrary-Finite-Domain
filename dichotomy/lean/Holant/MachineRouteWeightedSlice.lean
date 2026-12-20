import Holant.MachineTerminalRetainedSlice
import Holant.MachineRouteWeightedPair

/-! Extract the two endpoint unit factors and one spectator scalar
from a product-weighted local tensor slice. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Chart.Transfer
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j)
  (f g : Config D → K) (c : Kˣ) (h : ∀ k,D k → Kˣ)
  (factor : ∀ x,f x = ((c * ∏ k,h k (x k) : Kˣ) : K) * g x)

include factor in
/-- At fixed spectators, all other units combine into one scalar. -/
theorem readPairColumn_weighted (z : PairRest (D := D) i j) :
    readPairColumn i j different f z =
      slotWeightedPair (readPairColumn i j different g z) (h i) (h j)
        (c * ∏ p : ({i,j}ᶜ : Finset I),h p.val (z p)) := by
  ext x y
  let q := (pairWord (D := D) i j different).symm ((x,y),z)
  obtain ⟨qi,qj,qrest⟩ := pairWord_coordinates (D := D) i j different x y z
  have product : (∏ p,h p (q p)) = h i x * h j y *
      ∏ p : ({i,j}ᶜ : Finset I),h p.val (z p) := by
    rw [← Finset.prod_mul_prod_compl {i,j} (fun p => h p (q p)),
      Finset.prod_insert (by simpa using different),Finset.prod_singleton,← Finset.prod_coe_sort]
    rw [show q i = x from qi,show q j = y from qj]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    exact congrArg (h p.val) (qrest p)
  change f q = ((c * ∏ p : ({i,j}ᶜ : Finset I),h p.val (z p) : Kˣ) : K) *
    (h i x : K) * g q * (h j y : K)
  rw [factor q,product]
  simp only [Units.val_mul]
  ring

end Holant.Oracle.Chart.Weyl
