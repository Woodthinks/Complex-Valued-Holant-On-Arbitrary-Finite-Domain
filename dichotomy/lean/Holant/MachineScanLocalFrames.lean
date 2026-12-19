import Holant.MachineScanGridView
import Holant.ResidueLocalOrbit

/-! A local orbit comparison acts as the product of the incident wire
gauges. Its decomposition at a selected port is the one in `LocalView`. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Change
open scoped Classical Kronecker

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Field Ω] {X Y : I → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]

theorem BasisMap.product_split (a : ∀ i, BasisMap (X i) (Y i) Ω) (i : I) :
    (BasisMap.product a).u.submatrix (readOne Y i).symm (readOne X i).symm =
      (a i).u ⊗ₖ (BasisMap.product (fun j : Change.Other i => a j.val)).u := by
  ext y x
  obtain ⟨y,rfl⟩ := (readOne Y i).surjective y
  obtain ⟨x,rfl⟩ := (readOne X i).surjective x
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  let entry j := (a j).u (y j) (x j)
  change (∏ j, entry j) = entry i * ∏ j : Change.Other i, entry j.val
  rw [Finset.prod_coe_sort,← Finset.prod_mul_prod_compl {i} entry,Finset.prod_singleton]

variable {K : Type} [Field K] [Algebra K Ω] {π : Descent.Place Ω}
  {f : (∀ i, X i) → ℂ} {g : (∀ i, Y i) → K}

def LocalView.of_product (a : ∀ i, BasisMap (X i) (Y i) Ω) (i : I)
    (primal dual : (∀ i, X i) → π.A)
    (primal_eq : π.A.subtype ∘ primal = f) (dual_eq : π.A.subtype ∘ dual = star f)
    {c : Ω} (live : c ≠ 0)
    (value : algebraMap K Ω ∘ g = c • ((BasisMap.product a).u *ᵥ (π.reduce ∘ primal))) :
    LocalView π f g (BasisMap.product a) (a i) (readOne X i) (readOne Y i) where
  primal := primal
  dual := dual
  primal_eq := primal_eq
  dual_eq := dual_eq
  scale := c
  live := live
  value := value
  other := BasisMap.product (fun j : Change.Other i => a j.val)
  split := BasisMap.product_split a i

end Holant.Oracle.Chart.Transfer

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel.Filtration Pauli.Change
open scoped Classical

variable {I D K Ω : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
  [Field K] [Field Ω] [Algebra K Ω] {π : Descent.Place Ω}

def BasisMap.fromUnit (g : (Matrix D D Ω)ˣ) : BasisMap D D Ω where
  u := g.val
  v := g.inv
  uv := g.val_inv
  vu := g.inv_val

def LocalView.of_action (g : Physical.Group Ω I D) (i : I)
    {f : (I → D) → ℂ} {t : (I → D) → K}
    (primal dual : (I → D) → π.A) (primal_eq : π.A.subtype ∘ primal = f)
    (dual_eq : π.A.subtype ∘ dual = star f) {c : Ω} (live : c ≠ 0)
    (value : algebraMap K Ω ∘ t = c • Local.action (Local.plain g) (π.reduce ∘ primal)) :
    LocalView π f t (BasisMap.product (fun j => BasisMap.fromUnit (g j))) (BasisMap.fromUnit (g i))
      (readOne (fun _ : I => D) i) (readOne (fun _ : I => D) i) :=
  LocalView.of_product (fun j => BasisMap.fromUnit (g j)) i primal dual primal_eq dual_eq live value

end Holant.Oracle.Chart.Transfer
