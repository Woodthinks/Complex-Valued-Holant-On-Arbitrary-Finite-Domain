import Holant.ChannelFlagLocalChange
import Holant.ChannelFlagExtendBasis

/-! A change of paired frames can be composed into one isometry
on each port without changing the edge pairing. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Channel.Filtration Gauge Cook.Directed
open scoped Classical
variable {C D V : Type} [Fintype D] [DecidableEq D]
  {I : V → Type} (pin : (Σ v,I v) ≃ C × Bool)
  (g : Many.Group C D) (hg : ∀ c, Triangular.dot (g c) = 1)

def matrixAtPort (p : Σ v,I v) := primal (g (pin p).1) (pin p).2

include hg
theorem iso_at (p : Σ v,I v) : (matrixAtPort pin g p)ᴴ * matrixAtPort pin g p = 1 := by
  have hr := hg (pin p).1
  let A := g (pin p).1
  have hh : A.inv = A.valᴴ := left_inv_eq_right_inv A.inv_val hr
  unfold matrixAtPort primal
  split
  · change (A.invᵀ)ᴴ * A.invᵀ = 1
    have h : A.invᵀᴴ = A.valᵀ := by rw [hh]; ext; simp
    rw [h,← Matrix.transpose_mul,A.inv_val,Matrix.transpose_one]
  exact mul_eq_one_comm.mp hr

theorem dual_at (a b : Σ v,I v) (e : pin b = ((pin a).1,!(pin a).2)) :
    matrixAtPort pin g b = (matrixAtPort pin g a)ᴴᵀ := by
  have hd (c : C) : (g c).inv = (g c).valᴴ := left_inv_eq_right_inv (g c).inv_val (hg c)
  simp only [matrixAtPort,e,primal,hd]
  cases (pin a).2 <;> ext <;> simp

end Holant.Pauli.Sites
