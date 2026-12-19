import Holant.MachineRelayStep

/-!
# Products of alternating pure and physical traversals

A step first traverses an occupied pair in a ket and then the physical wire.
The orientations of the physical wire are both legal.  All matrices are
expressed in the original slot coordinates, before any basis change.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}

inductive Wire (W : N.Selection) :
    ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) ℂ → Prop where
  | forward (t : N.Sources) (a : (W.item t.val).Point) :
      Wire W ⟨t.val,a⟩ ⟨N.σ t.val,Profile.flip t (W.dual t) a⟩
        (Profile.wire t (W.dual t) a)
  | backward (t : N.Sources) (a : (W.item t.val).Point) :
      Wire W ⟨N.σ t.val,Profile.flip t (W.dual t) a⟩ ⟨t.val,a⟩
        (Profile.wire t (W.dual t) a)ᵀ

inductive Leap (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) :
    ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) ℂ → Prop where
  | pair (v : V) (a : W.LabelsAt v) (c : ℂ) (h : Ready (c • W.ketAt f v a))
      (i j : W.Positions v) (b : h.Bond i j) (Q : Paired (c • W.ketAt f v a) i j)
      {z : W.Point} {M : Matrix (SpaceAt (W.point v a j)) (SpaceAt z) ℂ}
      (e : W.Wire (W.point v a j) z M) :
      Leap W f (W.point v a i) z (let T : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := Q.W; T * M)

inductive Travel (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) :
    ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) ℂ → Prop where
  | refl (x : W.Point) : Travel W f x x 1
  | cons {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
      {P : Matrix (SpaceAt y) (SpaceAt z) ℂ}
      (h : W.Leap f x y M) (t : Travel W f y z P) :
      Travel W f x z (M * P)

def Period (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) (n : ℕ) : Prop :=
  ∀ x : W.Point, ¬ W.hit f x → ∀ M, W.Travel f x x M → ∃ c : ℂ, M ^ n = c • 1

variable {f : ∀ v, Config (Local I B v) → ℂ} {x y z : W.Point}
  {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
  {P : Matrix (SpaceAt y) (SpaceAt z) ℂ}

theorem Wire.passage (e : W.Wire x y M) : W.Passage f x y M := by
  cases e with
  | forward t a => exact .forward t a
  | backward t a => exact .backward t a

theorem Wire.reverse (e : W.Wire x y M) : W.Wire y x Mᵀ := by
  cases e with
  | forward t a => exact .backward t a
  | backward t a => rw [transpose_transpose]; exact .forward t a

theorem Leap.travel (e : W.Leap f x y M) : W.Travel f x y M := by
  simpa only [Matrix.mul_one] using Travel.cons e (.refl y)

theorem Travel.append (e : W.Travel f x y M) (g : W.Travel f y z P) :
    W.Travel f x z (M * P) := by
  induction e with
  | refl => simpa only [Matrix.one_mul] using g
  | cons h _ ih => rw [Matrix.mul_assoc]; exact .cons h (ih g)

end Sites.Selection

end Holant.Pauli

