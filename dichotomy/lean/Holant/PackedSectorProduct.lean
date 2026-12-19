import Holant.PackedSectorFrame

/-! On a fixed sector, the active coordinates of each edge may be split
into their two factors. A vertex table that factors across these coordinates
gives the product of the two contractions, with its local scalar collected. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Physical
open scoped Classical

variable {K C W : Type} [CommSemiring K] [Fintype C] [Fintype W]
  {I : W → Type} (pin : (Σ v, I v) ≃ C × Bool)
  {B R P : C → Type} [∀ e, Fintype (B e)] [∀ e, Fintype (R e)] [∀ e, Fintype (P e)]

/-- Split active fibre coordinates across two independently contracted
families, preserving all the original vertex incidences. -/
theorem contraction_product
    (factors : ∀ e, B e ≃ R e × P e)
    (scalar : W → K)
    (registered : ∀ v, (∀ i : I v, R (edge pin v i)) → K)
    (pure : ∀ v, (∀ i : I v, P (edge pin v i)) → K) :
    (∑ z : ∀ e, B e, ∏ v, scalar v *
      registered v (fun i => (factors (edge pin v i) (z (edge pin v i))).1) *
      pure v (fun i => (factors (edge pin v i) (z (edge pin v i))).2)) =
    (∏ v, scalar v) *
      (∑ r : ∀ e, R e, ∏ v, registered v (fun i => r (edge pin v i))) *
      (∑ p : ∀ e, P e, ∏ v, pure v (fun i => p (edge pin v i))) := by
  let e : (∀ e, B e) ≃ (∀ e, R e) × (∀ e, P e) :=
    (Equiv.piCongrRight factors).trans
      { toFun z := (fun i => (z i).1,fun i => (z i).2)
        invFun q i := (q.1 i,q.2 i)
        left_inv _ := rfl
        right_inv _ := rfl }
  have he (r : ∀ e, R e) (p : ∀ e, P e) (i : C) :
      factors i (e.symm (r,p) i) = (r i,p i) := by
    change factors i ((factors i).symm (r i,p i)) = _
    exact Equiv.apply_symm_apply _ _
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [he,Finset.prod_mul_distrib,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Data
open Matrix
open scoped Classical

variable {D : Type} [Fintype D] (d : Data D) (b : d.C → D)
  {B R P : d.C → Type} [∀ e, Fintype (B e)] [∀ e, Fintype (R e)] [∀ e, Fintype (P e)]

/-- The product identity on a sector in paired rectangular frames. The
scalar may depend on the sector and on the vertex. -/
theorem sectorValue_product_frames
    (U : ∀ e, Matrix (d.FibreSlot b e) (B e) d.K)
    (V : ∀ e, Matrix (B e) (d.FibreSlot b e) d.K)
    (paired : ∀ e, V e * U e = 1)
    (factors : ∀ e, B e ≃ R e × P e)
    (scalar : d.W → d.K)
    (registered : ∀ v, (∀ i : d.I v, R (Physical.edge d.pin v i)) → d.K)
    (pure : ∀ v, (∀ i : d.I v, P (Physical.edge d.pin v i)) → d.K)
    (expand : ∀ v (x : ∀ i : d.I v, d.FibreSlot b (Physical.edge d.pin v i)),
      d.table v (fun i =>
        Fiber.coord d.K (d.label (Physical.edge d.pin v i)) (b (Physical.edge d.pin v i)) (x i)) =
      ∑ y : ∀ i : d.I v, B (Physical.edge d.pin v i), (scalar v *
        registered v (fun i => (factors (Physical.edge d.pin v i) (y i)).1) *
        pure v (fun i => (factors (Physical.edge d.pin v i) (y i)).2)) *
        ∏ i, if Physical.dual d.pin v i then
          V (Physical.edge d.pin v i) (y i) (x i) else U (Physical.edge d.pin v i) (x i) (y i)) :
    d.sectorValue b =
      (∏ v, scalar v) *
        (∑ r : ∀ e, R e, ∏ v, registered v (fun i => r (Physical.edge d.pin v i))) *
        (∑ p : ∀ e, P e, ∏ v, pure v (fun i => p (Physical.edge d.pin v i))) := by
  rw [d.sectorValue_frames b U V paired _ expand]
  exact Physical.contraction_product d.pin factors scalar registered pure

end Holant.Channel.Filtration.Data
