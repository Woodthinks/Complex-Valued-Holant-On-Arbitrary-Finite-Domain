import Holant.MachineTour
import Holant.Covers

/-!
# Orienting a union of two perfect matchings

One matching gives the ends of a wire. The other pairs ends at
individual tensors. Traversing the two alternately gives two directed
orbits per component, including loops. Comparing their minima orients
each component without a choice oracle.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Orbit

abbrev End (n : ℕ) := Fin n × Bool
structure Pairing (n : ℕ) where
  join : End n → End n
  twice : ∀ v, join (join v) = v
  distinct : ∀ v, join v ≠ v

namespace Pairing
variable {n : ℕ}

def code : End n ≃ Fin (n*2) :=
  ((Equiv.refl (Fin n)).prodCongr Diagram.loopNo).trans finProdFinEquiv

def flip (s : End n) := (s.1,!s.2)
@[simp] theorem flip_flip (s : End n) : flip (flip s) = s := by simp [flip]
theorem flip_ne (s : End n) : flip s ≠ s := fun h => by
  have t := congrArg Prod.snd h
  simp [flip] at t

variable (P : Pairing n)
def advance : Equiv.Perm (End n) where
  toFun s := flip (P.join s)
  invFun s := P.join (flip s)
  left_inv s := by simp [P.twice]
  right_inv s := by simp [P.twice]

@[simp] theorem turn (s : End n) : P.advance (flip (P.advance s)) = flip s := by
  change flip (P.join (flip (flip (P.join s)))) = flip s
  rw [flip_flip,P.twice]

theorem forward (s : End n) (j : ℕ) :
    (⇑P.advance)^[j] (flip ((⇑P.advance)^[j] s)) = flip s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply P.advance j s,ih,turn]

theorem disjoint (s : End n) (k : ℕ) : (⇑P.advance)^[k] s ≠ flip s := by
  intro e
  let t := k / 2
  let p := (⇑P.advance)^[t] s
  have h : (⇑P.advance)^[t] (flip p) = flip s := P.forward s t
  rcases (show k = t+t ∨ k = t+(t+1) by dsimp [t]; omega) with h0|h1
  · rw [h0,Function.iterate_add_apply] at e
    exact flip_ne p ((P.advance.injective.iterate t) (h.trans e.symm))
  · rw [h1,Function.iterate_add_apply,Function.iterate_succ_apply' P.advance] at e
    have q : P.advance p = flip p := P.advance.injective.iterate t (e.trans h.symm)
    exact P.distinct p (by simpa [advance] using congrArg flip q)

def circuit : Equiv.Perm (Fin (n*2)) := (code.symm.trans P.advance).trans code

theorem follow (s : End n) (k : ℕ) :
    (⇑P.circuit)^[k] (code s) = code ((⇑P.advance)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' P.advance,ih]; simp [circuit]

def root (s : End n) := least P.circuit (code s)
theorem root_next (s : End n) : P.root (P.advance s) = P.root s := by
  have h : cycle P.circuit (code (P.advance s)) = cycle P.circuit (code s) := by
    rw [show code (P.advance s) = P.circuit (code s) from (P.follow s 1).symm,shifted]
  have eq (a b : Finset (Fin (n*2))) (ha : a.Nonempty) (hb : b.Nonempty)
      (u : a = b) : a.min' ha = b.min' hb := by subst b; rfl
  exact eq _ _ ⟨_,start _ _⟩ ⟨_,start _ _⟩ h

theorem distinct_roots (s : End n) : P.root s ≠ P.root (flip s) := by
  intro e
  have q : P.root s ∈ cycle P.circuit (code s) := Finset.min'_mem _ ⟨_,start _ _⟩
  have t : P.root s ∈ cycle P.circuit (code (flip s)) := by
    rw [e]
    exact Finset.min'_mem _ ⟨_,start _ _⟩
  have u : code (flip s) ∈ cycle P.circuit (code s) := by
    rw [← equal_cycles _ q,equal_cycles _ t]
    exact start _ _
  obtain ⟨j,_,h⟩ := Finset.mem_image.mp u
  rw [follow] at h
  exact P.disjoint s j.val (code.injective h)

end Pairing
end Holant.Oracle.Tour
