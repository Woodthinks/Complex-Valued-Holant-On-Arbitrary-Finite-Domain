import Holant.TorusRelabel
import Holant.TorusOpposite

/-! Naming the weights at all positions consistently, including loops. -/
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

namespace System
open Gauge Mixing
variable {D : Type} {L : System R g s e} {T : L.Choices}
    {Q : ∀ p, Rot (K p)} (H : Diagonal T Q)
    {a : ∀ p, K p → D}

structure Named (R : ∀ p, Set (Op (K p))) (Q : ∀ p, Rot (K p))
    (s : J ⊕ J ≃ (Σ v,I v)) (e : ∀ j, K (src s j) ≃ K (dst s j))
    (a : ∀ p, K p → D) : Prop where
  names : ∀ p, Weight.Names (toral (R p) (Q p)) (a p)
  opposite : ∀ j x, a (dst s j) (e j x) = a (src s j) x

include H in
theorem Diagonal.names (ix : ∀ p, K p ↪ D) : ∃ a : ∀ p, K p → D, Named R Q s e a := by
  choose A ha using fun j =>
    Weight.names_supported (toral (R (src s j)) (Q (src s j))) (ix (src s j))
  let B : ∀ k, K (s k) → D := fun k => match k with
    | .inl j => A j
    | .inr j => A j ∘ (e j).symm
  let b := Equiv.piCongrLeft (fun p => K p → D) s B
  have hb (k) : b (s k) = B k :=
    congrFun ((Equiv.piCongrLeft (fun p => K p → D) s).symm_apply_apply B) k
  have h₁ (j) : b (src s j) = A j := hb (.inl j)
  have h₂ (j) : b (dst s j) = A j ∘ (e j).symm := hb (.inr j)
  have h (j) (x) : b (dst s j) (e j x) = b (src s j) x := by
    rw [h₁,h₂,Function.comp_apply,Equiv.symm_apply_apply]
  have hu (j) : Weight.Names (toral (R (src s j)) (Q (src s j))) (b (src s j)) :=
    by rw [h₁]; exact ha j
  refine ⟨b,fun p => ?_,h⟩
  obtain ⟨k,rfl⟩ := s.surjective p
  cases k with
  | inl j => exact hu j
  | inr j => exact (hu j).change (e j) (H.transfer j) (h j)

def pricesAt (R : ∀ p, Set (Op (K p))) (Q : ∀ p, Rot (K p)) (a : ∀ p, K p → D)
    (p : Σ v, I v) := Weight.onLabels (toral (R p) (Q p)) (a p)

include H in
theorem Diagonal.labels (ha : Named R Q s e a) (j : J) :
    pricesAt R Q a (dst s j) = pricesAt R Q a (src s j) :=
  Weight.labels_eq (e j) (H.transfer j) (ha.opposite j)

include L in
theorem rational_at [Fintype D] (a : ∀ p, K p → D) (p : Σ v,I v) :
    Weight.extend (Weight.rational (pricesAt R Q a p)) = pricesAt R Q a p :=
  Weight.labels_rational _ fun _ h =>
    rational_tangent ((L.spot p.1).one_mem p.2) ((L.spot p.1).mul p.2) h

end System
end Holant.Pauli.Torus
