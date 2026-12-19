import Holant.MachineCycleSeed

/-!
# Assignment-independent route certificates

A formal route records only the successive wire ends. One terminal
test closes it back to its first wire. On a fixed pairing, every
proper matching route is exactly one of its selected directed cycles.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Function Orbit

structure Path (n : ℕ) where
  steps : ℕ
  position : Fin (steps+1) → End n

namespace Path
variable {n : ℕ} (p : Path n)

def Proper := (p.position 0).2 = false ∧ ∀ i, i ≠ 0 → (p.position 0).1 < (p.position i).1
def Follows (P : Pairing n) :=
  ∀ i, P.advance (p.position i) = p.position (finRotate _ i)

variable {p} {P : Pairing n}

theorem Follows.iter (h : p.Follows P) (i : Fin (p.steps+1)) :
    (⇑P.advance)^[i.val] (p.position 0) = p.position i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ,iterate_succ_apply',show i.val = i.castSucc.val from rfl,ih,h]
    exact congrArg p.position (finRotate_of_lt i.isLt)

theorem Follows.closes (h : p.Follows P) :
    IsPeriodicPt P.advance (p.steps+1) (p.position 0) := by
  change (⇑P.advance)^[p.steps+1] (p.position 0) = p.position 0
  rw [iterate_succ_apply']
  have a : (⇑P.advance)^[p.steps] (p.position 0) = p.position (Fin.last _) := h.iter (Fin.last p.steps)
  rw [a,h,finRotate_last]

theorem Follows.minimum (h : p.Follows P) (r : p.Proper) :
    P.Minimum (p.position 0) := by
  intro k
  let i : Fin (p.steps+1) := ⟨k % (p.steps+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have a : (⇑P.advance)^[k] (p.position 0) = p.position i :=
    (h.closes.iterate_mod_apply k).symm.trans (h.iter i)
  rw [a]
  by_cases q : i = 0
  · rw [q]
  · exact (r.2 i q).le

theorem Follows.le {p q : Path n} (h : p.Follows P) (k : q.Follows P) (r : q.Proper)
    (e : p.position 0 = q.position 0) : q.steps ≤ p.steps := by
  by_contra! u
  let i : Fin (q.steps+1) := ⟨p.steps+1,Nat.succ_lt_succ u⟩
  have a : (⇑P.advance)^[p.steps+1] (p.position 0) = p.position 0 := h.closes
  rw [e] at a
  have t : q.position 0 = q.position i := a.symm.trans (k.iter i)
  exact (r.2 i (by simp [i])).ne (congrArg Prod.fst t)

theorem Follows.unique {p q : Path n} (h : p.Follows P) (k : q.Follows P)
    (r : p.Proper) (s : q.Proper) (e : p.position 0 = q.position 0) : p = q := by
  have eq := Nat.le_antisymm (k.le h r e.symm) (h.le k s e)
  obtain ⟨a,f⟩ := p
  obtain ⟨b,g⟩ := q
  change a = b at eq
  subst b
  apply congrArg (Path.mk a)
  funext i
  exact (h.iter i).symm.trans ((congrArg ((⇑P.advance)^[i.val]) e).trans (k.iter i))

end Path

namespace Pairing
variable {n : ℕ} (P : Pairing n)

def track (j : Fin (count P.cycleMap)) : Path n where
  steps := steps P.cycleMap j
  position i := P.lead (flatten P.cycleMap ⟨j,i⟩)

theorem track_start (j) : (P.track j).position 0 = P.lead (seed P.cycleMap j) := rfl

theorem track_follows (j) : (P.track j).Follows P := by
  intro i
  change P.advance (P.lead (flatten _ ⟨j,i⟩)) = P.lead (flatten _ ⟨j,finRotate _ i⟩)
  exact (P.lead_next _).symm.trans (congrArg P.lead (next P.cycleMap j i).symm)

theorem track_proper (j) : (P.track j).Proper := by
  constructor
  · rw [P.track_start,P.seed_false]
  · intro i hi
    change (P.lead (seed P.cycleMap j)).1 < (P.lead (flatten _ ⟨j,i⟩)).1
    rw [lead_fst,lead_fst]
    apply lt_of_le_of_ne (seed_le P.cycleMap j _ (mem_cycle _ _ i.val))
    intro e
    have g : (⟨j,0⟩ : Points P.cycleMap) = ⟨j,i⟩ := (flatten P.cycleMap).injective e
    exact hi (eq_of_heq (Sigma.mk.inj g).2).symm

theorem tracks {p : Path n} (h : p.Proper) (k : p.Follows P) :
    ∃ j, p = P.track j := by
  have t : p.position 0 = ((p.position 0).1,false) := Prod.ext rfl h.1
  have m := k.minimum h
  rw [t] at m
  obtain ⟨j,a⟩ := P.seed_of_min _ m
  refine ⟨j,k.unique (P.track_follows j) h (P.track_proper j) ?_⟩
  rw [track_start,P.seed_false,a]
  exact t

end Pairing
end Holant.Oracle.Tour
