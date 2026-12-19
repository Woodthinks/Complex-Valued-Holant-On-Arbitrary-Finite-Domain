import Holant.CartanEdge
import Holant.CartanAssembly

/-! Construction of the simultaneous torus on an actual balanced graph. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)


abbrev rescaled (c : V → ℂ) : LocalKet I N.Kept := fun v => c v • N.activeKet v

theorem normalized_opposite (c : V → ℂ) (hc : ∀ v, c v ≠ 0)
    (hn : ∀ v, NormOne (N.rescaled c v)) (t : N.Sources) :
    mirror (N.orientedEquiv t) (marginal I N.Kept (N.rescaled c) t.val) =
      marginal I N.Kept (N.rescaled c) (N.σ t.val) := by
  have hs (p : Σ v,I v) : marginal I N.Kept (N.rescaled c) p =
      (c p.1 * star (c p.1)) • marginal I N.Kept N.activeKet p :=
    reduced_smul _ _ _
  have ht (p : Σ v,I v) : trace (marginal I N.Kept (N.rescaled c) p) = 1 :=
    reduced_trace _ _ (hn p.1)
  obtain ⟨z,hz⟩ := N.active_balance t
  let a := c t.val.1 * star (c t.val.1)
  let b := c (N.σ t.val).1 * star (c (N.σ t.val).1)
  let q := b*z/a
  have he : marginal I N.Kept (N.rescaled c) (N.σ t.val) =
      q • mirror (N.orientedEquiv t) (marginal I N.Kept (N.rescaled c) t.val) := by
    rw [hs,hs,hz,smul_smul]
    have h0 : a ≠ 0 := mul_ne_zero (hc _) (star_ne_zero.mpr (hc _))
    change (b*z) • _ = q • (mirrorLinear (N.orientedEquiv t) (a • _))
    rw [map_smul,smul_smul,show q * a = b * z from div_mul_cancel₀ _ h0]
    rfl
  have he' := congrArg Matrix.trace he
  rw [ht,Matrix.trace_smul,mirror_trace,ht,smul_eq_mul,mul_one] at he'
  rwa [← he',one_smul,eq_comm] at he

theorem tori [DecidableEq D] [Nonempty D] (H : Physical S) :
    ∃ (c : V → ℂ) (_ : ∀ v, c v ≠ 0)
      (L : Torus.System N.returnSet (N.rescaled c) N.sides N.orientedEquiv), Nonempty L.Choices := by
  choose c hc hn hg hf using N.normalized
  have hs : Torus.System N.returnSet (N.rescaled c) N.sides N.orientedEquiv :=
    ⟨fun v => (hg v).spot H (hn v) (hf v),
      fun t => ⟨N.oriented_gates t,N.normalized_opposite c hc hn t⟩⟩
  exact ⟨c,hc,hs,hs.choices⟩

end Holant.Pauli.Sites
