import Mathlib.Order.Filter.Germ.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field

/-!
# Algebraic specialization of real constants

An approximation records both the ordinary limit and all eventual exact
identities between the approximants. Denominators with nonzero limit
are units in this ring. This permits finite field towers without an
effectivity assumption on the original real constants.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization

open Filter Polynomial
open scoped Topology

abbrev Seq := Germ (atTop : Filter ℕ) ℝ

def seq : (ℕ → ℝ) →+* Seq := Germ.coeRingHom _

def Approx (a : ℝ) (u : Seq) :=
  ∃ f : ℕ → ℝ, seq f = u ∧ Tendsto f atTop (𝓝 a) ∧ ∀ n, IsAlgebraic ℚ (f n)

namespace Approx
variable {a b : ℝ} {u v : Seq}

theorem constant (h : IsAlgebraic ℚ a) : Approx a (Germ.const a) :=
  ⟨fun _ => a,rfl,tendsto_const_nhds,fun _ => h⟩

theorem zero : Approx 0 0 := constant isAlgebraic_zero

theorem one : Approx 1 1 := constant isAlgebraic_one

theorem add (h : Approx a u) (g : Approx b v) : Approx (a + b) (u + v) := by
  obtain ⟨f,rfl,hf,fa⟩ := h
  obtain ⟨g,rfl,hg,ga⟩ := g
  exact ⟨f + g,map_add seq _ _,hf.add hg,fun i => (fa i).add (ga i)⟩

theorem mul (h : Approx a u) (g : Approx b v) : Approx (a * b) (u * v) := by
  obtain ⟨f,rfl,hf,fa⟩ := h
  obtain ⟨g,rfl,hg,ga⟩ := g
  exact ⟨f * g,map_mul seq _ _,hf.mul hg,fun i => (fa i).mul (ga i)⟩

theorem pow (h : Approx a u) (n : ℕ) : Approx (a^n) (u^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem inv (h : Approx a u) (e : a ≠ 0) : Approx a⁻¹ u⁻¹ := by
  obtain ⟨f,rfl,hf,fa⟩ := h
  exact ⟨f⁻¹,rfl,hf.inv₀ e,fun i => (fa i).inv⟩

theorem unit (h : Approx a u) (e : a ≠ 0) : u * u⁻¹ = 1 := by
  obtain ⟨f,rfl,hf,_⟩ := h
  change seq (fun i => f i * (f i)⁻¹) = seq (fun _ => 1)
  apply Germ.coe_eq.mpr
  exact (hf.eventually_ne e).mono (fun i hi => mul_inv_cancel₀ hi)

theorem cancel (h : Approx a u) (e : a ≠ 0) {y z : Seq}
    (he : u * y = u * z) : y = z := by
  calc
    _ = u⁻¹ * (u * y) := by rw [← mul_assoc,mul_comm u⁻¹,h.unit e,one_mul]
    _ = u⁻¹ * (u * z) := by rw [he]
    _ = _ := by rw [← mul_assoc,mul_comm u⁻¹,h.unit e,one_mul]

theorem eval {K : Type} [Field K] (ι : K →+* ℝ) (φ : K →+* Seq)
    (c : ∀ t, Approx (ι t) (φ t)) (h : Approx a u) (p : K[X]) :
    Approx (p.eval₂ ι a) (p.eval₂ φ u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial i b => simpa only [eval₂_monomial] using (c b).mul (h.pow i)

end Approx
end Holant.Specialization
