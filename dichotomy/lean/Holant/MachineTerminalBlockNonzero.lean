import Holant.MachineTerminalGaugeNonzero

/-! A live native block remains live in the searched sector frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {D C W K : Type} [Fintype D] [Fintype C] [Fintype W] [Field K]
  {I : W → Type} [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  (pin : (Σ w,I w) ≃ C × Bool) {A B : C → Type}
  [∀ e,Fintype (A e)] [∀ e,Fintype (B e)]
  (U : ∀ e,Matrix D (A e) K) (V : ∀ e,Matrix (A e) D K)
  (Y : ∀ e,Matrix D (B e) K) (Z : ∀ e,Matrix (B e) D K)
  (P : C → Matrix D D K)
  (uv : ∀ e,U e * V e = P e) (vu : ∀ e,V e * U e = 1)
  (yz : ∀ e,Y e * Z e = P e) (zy : ∀ e,Z e * Y e = 1)

include uv vu yz zy

omit [Fintype C] [Fintype W] [(w : W) → Fintype (I w)] [(w : W) → DecidableEq (I w)] in
theorem activeChange_inverse (w : W) (i : I w) :
    activeChange pin Y Z U V w i * activeChange pin U V Y Z w i = 1 := by
  let e := edge pin w i
  have pair := paired_frame_compare (uv e) (vu e) (yz e) (zy e)
  unfold activeChange
  by_cases side : dual pin w i = true
  · simp only [ite_eq_left side]
    rw [← Matrix.transpose_mul,pair.1,Matrix.transpose_one]
  · simp only [ite_eq_right side]
    exact pair.1

omit [Fintype C] [Fintype W] in
theorem compressActive_change_nonzero (f : Input K D I) (w : W) :
    compressActive pin Y Z f w ≠ 0 ↔ compressActive pin U V f w ≠ 0 := by
  rw [compressActive_change pin U V Y Z P uv vu yz zy]
  exact kron_mulVec_ne_zero_iff (activeChange pin U V Y Z w) (activeChange pin Y Z U V w)
    (activeChange_inverse pin U V Y Z P uv vu yz zy w) (compressActive pin U V f w)

end Holant.Channel.Filtration.Physical
