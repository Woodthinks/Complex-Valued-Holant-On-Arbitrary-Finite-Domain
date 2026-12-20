import Holant.ClassicalRegisteredMask

/-! Propagation over an entire physical link. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {t : N.Sources}
  [DecidableEq D] [Nonempty D] [∀ p,DecidableEq (B p)]

namespace Profile

variable (U : N.Profile t.val) (R : N.Profile (N.σ t.val)) (H : Physical S)

include H in
theorem reached_flip_iff (d : R = U.reverse (t := t))
    (f : U.Point → Prop) (g : R.Point → Prop)
    (hp : ∀ y,f y ↔ g (flip t d y)) (x : U.Point) :
    U.Reached f x ↔ R.Reached g (flip t d x) := by
  subst R
  constructor
  · rintro ⟨m,hm,sub,real⟩
    exact ⟨m,hm,fun j a => (hp (j,x.2)).mp (sub j a),
      (U.realize_reverse_iff (t := t) H x.2 m).mpr real⟩
  rintro ⟨m,hm,sub,real⟩
  exact ⟨m,hm,fun j a => (hp (j,x.2)).mpr (sub j a),
    (U.realize_reverse_iff (t := t) H x.2 m).mp real⟩

end Profile

namespace Selection
open Change Assembly

variable (W : N.Selection) (f : ∀ v,Config (Local I B v) → ℂ) (H : Physical S)

include H in
theorem reached_edge {x y : W.Point} (e : W.acrossEdge x y) :
    (W.item x.1).Reached (fun t => W.hit f ⟨x.1,t⟩) x.2 ↔
      (W.item y.1).Reached (fun t => W.hit f ⟨y.1,t⟩) y.2 := by
  obtain ⟨s,u,rfl,rfl⟩ := e
  exact Profile.reached_flip_iff (W.item s.val) (W.item (N.σ s.val)) H (W.dual s)
    (fun p => W.hit f ⟨s.val,p⟩) (fun p => W.hit f ⟨N.σ s.val,p⟩)
    (fun p => W.hit_edge f ⟨s,p,rfl,rfl⟩) u

end Selection
end Holant.Pauli.Sites
