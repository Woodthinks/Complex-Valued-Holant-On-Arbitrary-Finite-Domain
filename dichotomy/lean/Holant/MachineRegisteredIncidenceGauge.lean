import Holant.MachineClosed
import Holant.ManyExpansion

/-! The vertex gauge of a choice of units on physical wires.
Repeated visits and loops are counted once at each incidence. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular
variable {D : Type} {F : Alphabet D} (G : Instance F)
  (scale : Fin G.edges → ℂˣ)

def incidenceGauge (v : Fin G.vertices) : ℂ :=
  ∏ i : ports G v,
    let p := Many.ends G ⟨v,i⟩
    if p.2 then (scale p.1).inv else (scale p.1).val

theorem incidenceGauge_product {V : Type} [Fintype V] (order : V ≃ Fin G.vertices) :
    (∏ v,incidenceGauge G scale (order v)) = 1 := by
  rw [order.prod_comp]
  have wire := (Many.ends G).prod_comp
    (fun p => if p.2 then (scale p.1).inv else (scale p.1).val)
  rw [Fintype.prod_sigma,Fintype.prod_prod_type] at wire
  refine wire.trans (Finset.prod_eq_one fun i _ => ?_)
  rw [Fintype.prod_bool]
  exact (scale i).inv_val

theorem incidenceGauge_ne (v : Fin G.vertices) : incidenceGauge G scale v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mp (show (∏ v,incidenceGauge G scale v) ≠ 0 from
    (incidenceGauge_product G scale (Equiv.refl _)).trans_ne one_ne_zero)
  exact Finset.mem_univ v

end Holant.Oracle.Modular
