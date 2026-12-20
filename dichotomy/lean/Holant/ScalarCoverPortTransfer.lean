import Holant.MachineTerminalPortGauge

/-! A port compression is determined by the two frame tables on the
chosen digits. The two frames can be over different scalar extensions. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {I D K J L : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Field K] [Field J] [Field L] [Algebra K J] [Algebra K L]
  {A B : I → Type}

theorem portCompress_transfer (φ : J →ₐ[K] L) (side : I → Bool)
    (U : ∀ i,Matrix D (A i) J) (V : ∀ i,Matrix (A i) D J)
    (Y : ∀ i,Matrix D (B i) L) (Z : ∀ i,Matrix (B i) D L)
    (f : (I → D) → K) (w : ∀ i,A i) (s : ∀ i,B i)
    (hl : ∀ i t,φ (U i t (w i)) = Y i t (s i))
    (hr : ∀ i t,φ (V i (w i) t) = Z i (s i) t) :
    φ (portCompress side U V (algebraMap K J ∘ f) w) =
      portCompress side Y Z (algebraMap K L ∘ f) s := by
  unfold portCompress Matrix.mulVec dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul]
  refine congrArg₂ (· * ·) ?_ (φ.commutes (f y))
  change φ (∏ i,portWrite side U V i (w i) (y i)) = ∏ i,portWrite side Y Z i (s i) (y i)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold portWrite
  cases side i
  · exact hr i (y i)
  · exact hl i (y i)

end Holant.Channel.Filtration.Physical
