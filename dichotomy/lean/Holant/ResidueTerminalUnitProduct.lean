import Holant.ResidueNativeBookFactors

set_option autoImplicit false

namespace Holant.Oracle.Modular

theorem unit_prod_val {I R : Type} [CommMonoid R] (s : Finset I) (g : I → Rˣ) :
    (∏ i ∈ s,g i).val = ∏ i ∈ s,(g i).val :=
  map_prod (Units.coeHom R) _ _

end Holant.Oracle.Modular
