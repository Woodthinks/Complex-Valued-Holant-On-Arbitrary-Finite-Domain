import Holant.CartanChoose
import Holant.CartanLocal
import Holant.CartanDual

/-! The real Lie system on all occupied incidence spaces. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Torus
open Matrix Channel Change Conditional Holant.Cartan Holant.Cartan.Network
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {V J : Type} {I : V → Type}
    [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    {K : (Σ v, I v) → Type} [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    [∀ p, DecidableEq (K p)]
    {R : ∀ p, Set (Op (K p))} {g : LocalKet I K}
    {s : J ⊕ J ≃ (Σ v, I v)}
    {e : ∀ j, K (src s j) ≃ K (dst s j)}

structure System (R : ∀ p, Set (Op (K p))) (g : LocalKet I K)
    (s : J ⊕ J ≃ (Σ v, I v)) (e : ∀ j, K (src s j) ≃ K (dst s j)) : Prop where
  spot : ∀ v, Spot (fun i => R ⟨v,i⟩) (g v)
  link : ∀ j, Link (R (src s j)) (R (dst s j)) (marginal I K g (src s j))
    (marginal I K g (dst s j)) (e j)

abbrev H (R : ∀ p, Set (Op (K p))) (g : LocalKet I K) (p : Σ v,I v) :=
  symmetries (R p) (marginal I K g p)

namespace System
variable (L : System R g s e)

theorem form_trace (p : Σ v,I v) (x y : H R g p) :
    ((L.spot p.1).form p.2).inner x y = (trace (x.val * y.val * marginal I K g p)).re := by
  let A := Change.Bundle.one (Local I K p.1) p.2
  change (star (slot A x (g p.1)) ⬝ᵥ slot A y (g p.1)).re = _
  rw [slot_dot,x.property.2.1.eq]
  rfl

def pairing : Pairing s (fun v => (L.spot v).bracket) (fun v => (L.spot v).form) where
  swap j := (L.link j).swap
  adj j x y := (L.form_trace (dst s j) ((L.link j).swap x) y).trans
    ((congrArg Complex.re ((L.link j).trace x y)).trans
      (L.form_trace (src s j) x ((L.link j).swap.symm y)).symm)
  anti j x y := Subtype.ext (mirror_br (e j) x.val y.val)

abbrev Choices := Tori L.pairing (fun v => (L.spot v).flow)

theorem choices [Fintype V] [Fintype J] : Nonempty L.Choices :=
  Holant.Cartan.Network.choose _ _

end System
end Holant.Pauli.Torus
