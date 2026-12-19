import Holant.TorusRepresent
import Holant.TorusNames

/-! The weights on both ends of an edge have identical distributions. -/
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

open Holant.Pauli.Change.Torus
abbrev localQ (Q : ∀ p, Rot (K p)) (v : V) (i : I v) := Q ⟨v,i⟩
abbrev supportAt (Q : ∀ p, Rot (K p)) (g : LocalKet I K) (v : V) :=
  Rows (localQ Q v) (g v)

def frequency (Q : ∀ p, Rot (K p)) (g : LocalKet I K) (p : Σ v,I v) :=
  Weight.marginal (letter (localQ Q p.1) (g p.1) p.2) (prob (localQ Q p.1) (g p.1))

include H in
theorem Diagonal.freq (p : Σ v,I v) :
    realRotate (Q p) (System.frequency Q g p) = marginal I K g p := by
  obtain ⟨z,_,he⟩ := (H.1 p.1).log_density p.2 (g p.1) (fun _ h => h)
    ((L.spot p.1).full p.2) ((L.spot p.1).log p.2)
  have hu : System.frequency Q g p = Real.exp ∘ z := by
    funext x
    exact (one_mul _).symm.trans ((represents_self (Q := localQ Q p.1) (g := g p.1)).density p.2 _ he x)
  rw [hu]
  exact he

include H in
theorem Diagonal.balance (j : J) :
    frequency Q g (dst s j) = frequency Q g (src s j) ∘ (e j).symm := by
  apply read_inj (Q (dst s j))
  change realRotate _ _ = realRotate _ _
  rw [H.freq,← (L.link j).state,← H.freq,H.2,mirror_real]

def distribution (Q : ∀ p, Rot (K p)) (g : LocalKet I K) (a : ∀ p, K p → D) (p : Σ v,I v) :=
  Weight.marginal (a p ∘ letter (localQ Q p.1) (g p.1) p.2) (prob (localQ Q p.1) (g p.1))

include H in
theorem Diagonal.symmetric (ha : Named R Q s e a) (j : J) :
    distribution Q g a (dst s j) = distribution Q g a (src s j) := by
  funext d
  rw [distribution,distribution,Weight.combine,Weight.combine]
  change Weight.marginal _ (frequency Q g (dst s j)) d =
    Weight.marginal _ (frequency Q g (src s j)) d
  rw [H.balance j,Weight.marginal,Weight.marginal,← (e j).sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [ha.opposite,Function.comp_apply,Equiv.symm_apply_apply]

end System
end Holant.Pauli.Torus
