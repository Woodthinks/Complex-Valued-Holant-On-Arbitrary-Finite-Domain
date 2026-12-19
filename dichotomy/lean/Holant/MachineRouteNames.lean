import Holant.MachineRouteTest
import Holant.MachineCapacity

/-!
# Prefix alphabets in the bit model

One traversal suffices to obtain the alphabet at any specified prefix.
The order at a step is the order of distinct keys left by deduplication.
Neither an ordering of all possible histories nor a primitive element
of the field is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
variable {U Y : Type} {enc : U → Word} {code : Y → Word} {X A : U → Type}
variable [∀ u, DecidableEq (A u)] {a : ∀ u, A u → Word} {P : ∀ u, Plan (X u) (A u)} {w : ℕ}

structure Names (enc : U → Word) {X A : U → Type} [∀ u, DecidableEq (A u)]
    (a : ∀ u, A u → Word) (P : ∀ u, Plan (X u) (A u)) (w : ℕ) : Prop where
  unique : ∀ u, Function.Injective (a u)
  width : ∀ u i, ((P u).names i).length ≤ w
  bound : ∃ m, PolyCost (fun u => (enc u).length) m ∧ ∀ u v, (a u v).length ≤ m u
  steps : Counts enc (fun u => (P u).steps)
  initial : Tape enc (fun u => Tape.array (a u)) (fun u => (P u).initial)
  next : ∀ {Y : Type} {code : Y → Word} (r : Y → U) (i : ∀ y, Fin (P (r y)).steps)
    (v : ∀ y, A (r y)), Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Tape code (fun y => a (r y)) v →
    Tape code (fun y => Tape.array (a (r y))) (fun y => (P (r y)).next (i y) (v y))

namespace Names
variable (h : Names enc a P w)
include h

theorem read (r : Y → U) (hr : Computes code (fun y => enc (r y))) :
    Names code (fun y => a (r y)) (fun y => P (r y)) w where
  unique y := h.unique (r y)
  width y := h.width (r y)
  bound := by
    obtain ⟨m,⟨p,b⟩,t⟩ := h.bound
    exact ⟨fun y => m (r y),hr.length.trans ⟨p,fun y => b (r y)⟩,fun y => t (r y)⟩
  steps := h.steps.read _ hr
  initial := h.initial.read _ hr
  next q i v hq := h.next (r ∘ q) i v (hr.read _ hq)

variable {i : ∀ u, Fin ((P u).steps+1)} (hi : Counts enc (fun u => (i u).val))
include hi

theorem list :
    Tape enc (fun u => Tape.array (a u)) (fun u => (P u).names (i u)) := by
  obtain ⟨m,b,t⟩ := h.bound
  refine Tape.scan (fun u => (P u).levels) hi (h.initial.dedup h.unique) ?_
    ((PolyCost.const _ w).array b) ?_
  · intro Y code r j hj hr ht hs
    let k (y) : Fin (P (r y)).steps := ⟨j y,lt_of_lt_of_le (hj y) (Nat.le_of_lt_succ (i (r y)).isLt)⟩
    have z := hs.flatMap (b := fun y => a (r y)) (f := fun y => (P (r y)).next (k y))
      (fun q v hq hv => h.next (r ∘ q) (fun z => k (q z)) v (hr.read _ hq) (ht.read _ hq) hv)
    apply (z.dedup (fun y => h.unique (r y))).cong
    intro y
    simp only [Plan.levels,show j y < (P (r y)).steps from (k y).isLt,dite_true,k]
  · intro u j hj
    exact Tape.array_bound _ _ (h.width u ⟨j,lt_of_le_of_lt hj (i u).isLt⟩) (fun v _ => t _ v)

theorem size : Counts enc (fun u => (P u).test.size (i u)) := (h.list hi).count

theorem key {j : ∀ u, Fin ((P u).names (i u)).length} (hj : Counts enc (fun u => (j u).val)) :
    Tape enc a (fun u => (P u).key (i u) (j u)) :=
  (h.list hi).getIndex (i := j) hj

end Names
end Holant.Oracle.Routing
