import Holant.TorusTuple
import Holant.TorusObservable
import Holant.TorusGroup

/-! Restriction of the diagonal masses to the support of the starting array. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus
variable {D : Type} {Q : ∀ i, Rot (K i)}

def letter (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) (i : I) (x : Rows Q g) := x.val i

structure Represents (Q : ∀ i, Rot (K i)) (g f : Config K → ℂ) (p : Rows Q g → ℝ)
    (c : ℝ) : Prop where
  scalar : 0 < c
  live : ∀ x, turn Q f x ≠ 0 ↔ turn Q g x ≠ 0
  test : ∀ x : Rows Q g, mass Q f x.val = c * p x

variable {p : Rows Q g → ℝ} {c : ℝ} {f : Config K → ℂ}

omit [∀ i, Nonempty (K i)] in
theorem represents_self : Represents Q g g (prob Q g) 1 :=
  ⟨one_pos,fun _ => Iff.rfl,fun _ => (one_mul _).symm⟩

omit [∀ i, Nonempty (K i)] in
theorem Represents.moment (h : Represents Q g f p c) (i : I) (u : Config K → ℝ) (a : K i) :
    c * Weight.marginal (letter Q g i) (fun x => p x * u x.val) a =
      Weight.marginal (fun x : Config K => x i) (fun x => mass Q f x * u x) a := by
  rw [← Weight.homogeneous]
  have e (x : Rows Q g) : c * (p x * u x.val) = mass Q f x.val * u x.val := by
    rw [← mul_assoc,h.test]
  rw [funext e]
  exact Weight.restrict (P := fun x => turn Q g x ≠ 0) (fun x => x i) (fun x => mass Q f x * u x) (by
    intro x hx
    have hz : turn Q f x = 0 := not_not.mp fun he => hx ((h.live x).mp he)
    simp [mass,hz]) a

theorem Represents.density (h : Represents Q g f p c) (i : I) (r : K i → ℝ)
    (hr : realRotate (Q i) r = reduced f (one K i)) (a : K i) :
    c * Weight.marginal (letter Q g i) p a = r a := by
  rw [← marginal_diagonal Q f i r hr a]
  simpa using h.moment i (fun _ => 1) a

theorem Represents.weight {L : Choice R g} (H : L.Frames Q)
    (h : Represents Q g f p c) (hf : Spot R f) (i : I) :
    ∃ z ∈ toral (R i) (Q i), ∀ a, c * Weight.marginal (letter Q g i) p a = Real.exp (z a) := by
  obtain ⟨z,hz,he⟩ := H.log_density i f (fun x => (h.live x).mp) (hf.full i) (hf.log i)
  exact ⟨z,hz,h.density i _ he⟩

end Torus
end Holant.Pauli.Change
