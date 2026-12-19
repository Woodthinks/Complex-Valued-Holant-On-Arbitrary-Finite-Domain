import Holant.TorusDistribution
import Holant.TorusAligned
import Holant.TorusLaw

/-! The signed price and deletion law for an entire balanced network. -/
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
variable {C : Type} {pin : (Σ v,I v) ≃ C × Bool}
    (ha : Named R Q s e a) (hc : Aligned s pin)
    (hf : ∀ v, Tiltable (fun i => R ⟨v,i⟩) (localQ Q v) (g v))

def pattern (pin : (Σ v,I v) ≃ C × Bool) (Q : ∀ p, Rot (K p))
    (g : LocalKet I K) (a : ∀ p, K p → D) : Weight.Pattern C D I (supportAt Q g) :=
  ⟨pin,fun v i => a ⟨v,i⟩ ∘ letter (localQ Q v) (g v) i⟩

def prices (pin : (Σ v,I v) ≃ C × Bool) (R : ∀ p, Set (Op (K p))) (Q : ∀ p, Rot (K p))
    (a : ∀ p, K p → D) (c : C) := Weight.rational (pricesAt R Q a (pin.symm (c,false)))

def variation (R : ∀ p, Set (Op (K p))) (Q : ∀ p, Rot (K p)) (g : LocalKet I K) (v : V) :=
  values (fun i => R ⟨v,i⟩) (localQ Q v) (g v)

def law (Q : ∀ p, Rot (K p)) (g : LocalKet I K) (x : Σ v, supportAt Q g v) :=
  prob (localQ Q x.1) (g x.1) x.2

include H ha hc in
theorem real_prices [Fintype D] (p : Σ v,I v) :
    Weight.extend (prices pin R Q a (pin p).1) = pricesAt R Q a p := by
  rw [prices,rational_at (L := L)]
  exact hc.at_port _ (H.labels ha) p

include H ha hf
theorem stability [Fintype D] (pin : (Σ v,I v) ≃ C × Bool) :
    (pattern pin Q g a).Stable (variation R Q g) (law Q g) where
  span v hv :=
    ⟨atSlot (fun i => R ⟨v,i⟩) (localQ Q v) (g v),
      span (localChoice T v),
      stable (H.1 v) (hf v) (a := fun i => a ⟨v,i⟩) (fun i => ha.names ⟨v,i⟩)⟩
  atomic v hv := by
    let : IsEmpty (I v) := hv
    infer_instance

include hc
theorem balance [Fintype V] [Fintype C] [Fintype D] :
    (pattern pin Q g a).Law (prices pin R Q a) (variation R Q g) (law Q g) where
  positive _ := positive _
  total v := prob_total (localQ Q v) (g v) (L.spot v).norm
  constants v c := constant_mem c
  labels v i z hz := by
    change z ∈ Weight.extend (prices pin R Q a (pin ⟨v,i⟩).1) at hz
    rw [real_prices H ha hc] at hz
    exact atSlot_le i ⟨_,hz.1,rfl⟩
  equal := by
    rintro ⟨c,d⟩
    rw [Weight.Pattern.side_mass,Weight.Pattern.side_mass]
    exact congrFun (hc.related _ (H.symmetric ha) c) d
  log_mem v i u hu := by
    change _ ∈ Weight.extend (prices pin R Q a (pin ⟨v,i⟩).1)
    rw [real_prices H ha hc]
    exact response (H.1 v) (hf v) (a := fun j => a ⟨v,j⟩) (fun j => ha.names ⟨v,j⟩) i u hu

end System
end Holant.Pauli.Torus
