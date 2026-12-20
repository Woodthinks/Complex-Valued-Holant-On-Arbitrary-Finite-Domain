import Holant.MachineTerminalPortGauge

/-! Portwise equality of both padded charts controls their product
on an arbitrary port assignment, with the direction chosen per port. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl

theorem port_sum_equal {I D K J L : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [Field K] [Field J] [Field L] [Algebra K J] [Algebra K L]
    {A : I → Type} [∀ i,Fintype (A i)]
    (φ : J →ₐ[K] L) (side : I → Bool) (P Q : I → D → J) (f : (I → D) → K)
    (U : ∀ i,Matrix D (A i) L) (V : ∀ i,Matrix (A i) D L) (z : ∀ i,A i)
    (h : ∀ i b,φ (P i b) = U i b (z i) ∧ φ (Q i b) = V i (z i) b) :
    φ (∑ x : I → D,(∏ i,if side i then P i (x i) else Q i (x i)) * algebraMap K J (f x)) =
      portCompress side U V (algebraMap K L ∘ f) z := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul,φ.commutes,map_prod]
  apply congrArg (· * algebraMap K L (f y))
  apply Finset.prod_congr rfl
  intro i _
  unfold portWrite
  cases side i
  · exact (h i (y i)).2
  · exact (h i (y i)).1

end Holant.Channel.Filtration.Physical
