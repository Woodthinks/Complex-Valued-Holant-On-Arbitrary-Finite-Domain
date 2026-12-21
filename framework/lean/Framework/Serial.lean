import Holant.Network
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! Two real coordinates and the serial lift on ordinary incidence diagrams. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Realification
open Matrix

def block (z : ℂ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => if a=b then z.re else if a then z.im else -z.im

theorem block_mul (z w : ℂ) : block (z*w) = block z * block w := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,block,Complex.mul_re,Complex.mul_im] <;> ring

def phi : ℂ →+* Matrix Bool Bool ℝ where
  toFun := block
  map_zero' := by ext i j; cases i <;> cases j <;> simp [block]
  map_one' := by ext i j; cases i <;> cases j <;> simp [block]
  map_mul' := block_mul
  map_add' := by
    intro z w
    ext i j
    cases i <;> cases j <;> simp [block]
    ring

theorem trace_block (z : ℂ) : trace (phi z) = 2*z.re := by
  simp [phi,block,Matrix.trace,two_mul]

variable {I V E B D : Type} {r : I → ℕ}
    (G : Wiring r V E B) (f : (i : I) → (Fin (r i) → D) → ℂ)
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]

def serial (x : B → D) : Matrix Bool Bool ℝ :=
  ∑ u : E → D, ((Finset.univ : Finset V).toList.map
    (fun v => phi (f (G.label v) (G.port u x v)))).prod

theorem serial_open (x : B → D) : serial G f x = phi (G.eval f x) := by
  rw [serial,Wiring.eval,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold Wiring.term
  rw [← Finset.prod_map_toList,map_list_prod,List.map_map]
  rfl

theorem serial_closed (x : B → D) :
    trace (serial G f x) = 2*(G.eval f x).re ∧
    trace (phi Complex.I * serial G f x) = -2*(G.eval f x).im := by
  rw [serial_open,← map_mul,trace_block,trace_block,Complex.I_mul_re,neg_mul,mul_neg]
  exact ⟨rfl,rfl⟩

end Holant.Framework.Realification
