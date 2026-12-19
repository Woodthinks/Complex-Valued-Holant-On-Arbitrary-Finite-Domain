import Holant.MachineWeylReorder

/-! The old retained axis and its numbered copy can use the same
coordinates with different dependent types. An entrywise heterogeneous identity
then turns the heterogeneous line register equality into the exact
submatrix equation for the product-line test. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl

open Matrix
open scoped Classical

variable {X Y K : Type} [Nonempty X] {n m : ℕ}

theorem reframe_fin_register (p : X ≃ Y) (hp : ∀ x, HEq (p x) x) (hm : n = m)
    {Q : Fin n → Matrix (X × X) (X × X) K} {R : Fin m → Matrix (Y × Y) (Y × Y) K}
    (h : HEq Q R) :
    ∀ j : Fin m, ∃ i : Fin n, Q i = (R j).submatrix (p.prodCongr p) (p.prodCongr p) := by
  subst m
  have ht : Y = X := type_eq_of_heq (hp (Classical.arbitrary X))
  subst Y
  have ep : p = Equiv.refl X := Equiv.ext fun x => eq_of_heq (hp x)
  subst p
  obtain rfl := eq_of_heq h
  exact fun j => ⟨j,rfl⟩

end Holant.Oracle.Chart.Weyl
