import Holant.ClassicalToralMark
import Holant.ChannelFlagDualFrame

/-!
# Simultaneous toral bases on opposite incidences

The occupied chart at the reverse incidence is obtained by entrywise
conjugation and transport of its active labels. This fixes one compatible
choice of product bases for the entire network, including loops.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli
namespace Sites

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v} {t : N.Sources}

namespace Profile

structure Diagonal (W : N.Profile p) (r : N.Toral) where
  F : ∀ j i, Rot (W.L.T j i)
  label : ∀ j, Config (W.L.T j) → N.Kept p
  fit : ∀ j, Slot.Toral.Fits (N.rotated r.Q p) (W.L.V j) (F j)
    (toral (N.returnSet p) (r.Q p)) (label j)

variable {W : N.Profile t.val} (A : W.Diagonal r)

theorem reverse_view (j : W.J) (x : N.Kept t.val) (a : Config (W.L.T j)) :
    Slot.Toral.view (T := W.L.T j) (N.rotated r.Q (N.σ t.val)) ((W.reverse (t := t)).L.V j)
      (fun i => FiniteForm.opposite (A.F j i)) (N.orientedEquiv t x) a =
      star (Slot.Toral.view (N.rotated r.Q t.val) (W.L.V j) (A.F j) x a) := by
  let R : Matrix D (Config (W.L.T j)) ℂ := (W.reverse (t := t)).L.V j
  have e (d : D) (b : Config (W.L.T j)) :
      R (N.e t.val d) b = star (W.L.V j d b) :=
    reverse_entry (N.e t.val) (W.L.V j) d b
  unfold Slot.Toral.view
  rw [Matrix.mul_apply,Matrix.mul_apply,star_sum,
    ← (N.e t.val).sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold Slot.Toral.columns
  rw [Matrix.conjTranspose_apply,N.rotated_column _ r.frames.2,Matrix.conjTranspose_apply,
    star_mul,mul_comm]
  apply congrArg (· * _)
  change (R * kron (fun i => (FiniteForm.opposite (A.F j i)).val)) (N.e t.val d) a = _
  rw [Matrix.mul_apply,Matrix.mul_apply,star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [e,kron,kron,Matrix.of_apply,Matrix.of_apply,star_mul,mul_comm,star_prod]
  rfl

def Diagonal.reverse (A : W.Diagonal r) :
    (W.reverse (t := t)).Diagonal r where
  F j i := FiniteForm.opposite (A.F j i)
  label j a := N.orientedEquiv t (A.label j a)
  fit j := by
    change W.J at j
    change Slot.Toral.Fits (T := W.L.T j) (N.rotated r.Q (N.σ t.val))
      ((W.reverse (t := t)).L.V j) (fun i => FiniteForm.opposite (A.F j i))
      (toral (N.returnSet (N.σ t.val)) (r.Q (N.σ t.val)))
      (fun a => N.orientedEquiv t (A.label j a))
    refine ⟨?_,?_⟩
    · intro a
      rw [reverse_view A j]
      exact star_ne_zero.mpr ((A.fit j).nonzero a)
    intro y a hy z hz
    obtain ⟨x,rfl⟩ := (N.orientedEquiv t).surjective y
    rw [reverse_view A j] at hy
    have h : z ∘ N.orientedEquiv t ∈ toral (N.returnSet t.val) (r.Q t.val) := by
      apply (r.frames.transfer t _).mp
      have he : (z ∘ N.orientedEquiv t) ∘ (N.orientedEquiv t).symm = z := by
        funext i
        simp
      exact he.symm ▸ hz
    exact (A.fit j).reads x a (star_ne_zero.mp hy) _ h

end Profile

namespace Selection

variable (W : N.Selection) (r : N.Toral)

abbrev Diagonal := ∀ p, (W.item p).Diagonal r

def Dual (A : W.Diagonal r) : Prop :=
  ∀ t : N.Sources, HEq (A (N.σ t.val)) ((A t.val).reverse (t := t))

theorem diagonalize [DecidableEq D] (H : Physical S) :
    ∃ A : W.Diagonal r, W.Dual r A := by
  have localBasis (t : N.Sources) : Nonempty ((W.item t.val).Diagonal r) := by
    choose F t' h using fun j => r.frames_at (W.item t.val) j H
    exact ⟨⟨F,t',h⟩⟩
  let U := fun t => Classical.choice (localBasis t)
  let L : ∀ q : N.Sources ⊕ N.Sources, (W.item (N.sides q)).Diagonal r
    | .inl t => U t
    | .inr t => cast (congrArg (fun A => Profile.Diagonal A r) (W.dual t).symm)
        ((U t).reverse (t := t))
  let F := Equiv.piCongrLeft (fun p => (W.item p).Diagonal r) N.sides L
  have hq (q : N.Sources ⊕ N.Sources) : F (N.sides q) = L q :=
    congrFun ((Equiv.piCongrLeft (fun p => (W.item p).Diagonal r) N.sides).symm_apply_apply L) q
  refine ⟨F,?_⟩
  intro t
  have h1 : F t.val = U t := hq (.inl t)
  have h2 : F (N.σ t.val) = L (.inr t) := hq (.inr t)
  rw [h1,h2]
  exact cast_heq (congrArg (fun A => Profile.Diagonal A r) (W.dual t).symm)
    ((U t).reverse (t := t))

end Selection
end Sites

end Holant.Pauli

