import Holant.TorusSites

/-! Padding all edge names, while preserving the supported weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

def name (c : J) (d : D) :=
  let p := pin.symm (c,false)
  r.a p (Function.invFun (N.code p) d)

def pairAt (p : Σ v,I v) (d z : D) : Prop :=
  ∃ i, N.code p i = d ∧ r.a p i = z

theorem paired (t : N.Sources) :
    r.pairAt (dst N.sides t) = r.pairAt (src N.sides t) := by
  funext d z
  apply propext
  have e (i) : r.a (N.σ t.val) (N.orientedEquiv t i) = r.a t.val i :=
    r.names.opposite t i
  change (∃ i, N.code (N.σ t.val) i = d ∧ r.a (N.σ t.val) i = z) ↔
    (∃ i, N.code t.val i = d ∧ r.a t.val i = z)
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,rfl⟩ := (N.orientedEquiv t).surjective i
    rw [N.code_oriented,e] at hi
    exact ⟨x,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨N.orientedEquiv t i,by rw [N.code_oriented,e]; exact hi⟩

variable {pin}
theorem name_code (h : Aligned N.sides pin) (p : Σ v,I v) (i : N.Kept p) :
    r.name pin (pin p).1 (N.code p i) = r.a p i := by
  have ht : r.pairAt p (N.code p i) (r.a p i) := ⟨i,rfl,rfl⟩
  rw [← h.at_port r.pairAt r.paired p] at ht
  obtain ⟨x,hx,he⟩ := ht
  rw [name,← hx,Function.leftInverse_invFun (N.code _).injective]
  exact he

theorem name_live (h : Aligned N.sides pin) (p : Σ v,I v) (d : D) :
    ∃ x, r.a p x = r.name pin (pin p).1 d := by
  let q := pin.symm ((pin p).1,false)
  let y := Function.invFun (N.code q) d
  have ht : r.pairAt q (N.code q y) (r.name pin (pin p).1 d) := ⟨y,rfl,rfl⟩
  rw [show r.pairAt q = r.pairAt p from h.at_port r.pairAt r.paired p] at ht
  exact ⟨ht.choose,ht.choose_spec.2⟩

theorem tangent (h : Aligned N.sides pin) (p : Σ v,I v) (q : D → ℝ)
    (hq : q ∈ Weight.extend (r.prices pin (pin p).1)) :
    Mixing.realRotate (r.Q p) (fun i => q (r.name pin (pin p).1 (N.code p i))) ∈
      Mixing.tangent (N.returnSet p) := by
  rw [prices,System.real_prices r.frames r.names h] at hq
  simp only [r.name_code h]
  exact hq.1

theorem attained (v : V) (i : I v) (x : N.Kept ⟨v,i⟩) :
    ∃ t : r.tuples v, t.val i = x := by
  let Q := System.localQ r.Q v
  let g := N.rescaled r.c v
  obtain ⟨z,_,he⟩ := (Change.Torus.represents_self (Q := Q) (g := g)).weight
    (r.frames.1 v) (r.L.spot v) i
  by_contra! hn
  have hz : Weight.marginal (Change.Torus.letter Q g i) (Change.Torus.prob Q g) x = 0 :=
    Finset.sum_eq_zero fun t _ => ite_eq_right (hn t)
  exact (Real.exp_pos _).ne' ((he x).symm.trans (by rw [hz,mul_zero]))

end Toral
end Holant.Pauli.Sites
