import Holant.MachineTransitionTape
import Holant.MachineTransitionPath
import Holant.MachineRouteTest

/-!
# Compatible products of local visits

A key stores the starting block, current block and actual transfer
map. A local choice advances exactly when its incoming block matches.
A terminal comparison of endpoint blocks precedes the trace test.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open ClassicalSum.Cycle Routing

variable {X K : Type} {d b : ℕ}

def multiply [Field K] (u v : Key b d K) : Key b d K :=
  (u.1,v.2.1,u.2.2 * v.2.2)

def attach [Field K] (u v : Key b d K) : Option (Key b d K) :=
  if u.2.1 = v.1 then some (multiply u v) else none

def terminal [Field K] [DecidableEq K] (u : Key b d K) : Bool :=
  decide (u.1 = u.2.1 ∧ partialTrace u.2.2 ≠ 0)

structure Schedule (X : Type) (b d : ℕ) (K : Type) where
  steps : ℕ
  initial : List (Key b d K)
  options : Fin steps → List (Key b d K)
  enter : X → Option (Key b d K)
  action : Fin steps → X → Option (Key b d K)

namespace Schedule
variable (S : Schedule X b d K)

def available (x : X) : Prop :=
  (∀ u, S.enter x = some u → u ∈ S.initial) ∧
  ∀ i v, S.action i x = some v → v ∈ S.options i

variable [Field K] [DecidableEq K]

def run : Plan X (Key b d K) where
  steps := S.steps
  initial := S.initial
  next i u := (S.options i).filterMap (attach u)
  enter := S.enter
  act i x u := (S.action i x).bind (attach u)
  winning := terminal

theorem covered {x : X} (h : S.available x) : S.run.covered x := by
  refine ⟨h.1,?_⟩
  intro i a b e
  obtain ⟨v,g,t⟩ := Option.bind_eq_some_iff.mp e
  exact List.mem_filterMap.mpr ⟨v,h.2 _ _ g,t⟩

variable {S}

theorem computes {x : X} (h : S.available x) (z : Fin (S.steps+1) → Key b d K)
    (a : S.enter x = some (z 0))
    (q : ∀ i : Fin S.steps, (S.action i x).bind (attach (z i.castSucc)) = some (z i.succ)) :
    S.run.test.accepts x ↔ terminal (z (Fin.last _)) = true := by
  rw [S.run.correct (S.covered h)]
  constructor
  · rintro ⟨t,e,r,g⟩
    have u (i : Fin (S.steps+1)) : t i = z i := by
      induction i using Fin.induction with
      | zero => exact Option.some.inj (e.symm.trans a)
      | succ i ih =>
        have v := r i
        change (S.action i x).bind (attach (t i.castSucc)) = some (t i.succ) at v
        rw [ih] at v
        exact Option.some.inj (v.symm.trans (q i))
    rw [← u]
    exact g
  · exact fun g => ⟨z,a,q,g⟩

end Schedule

section Prefix
variable [Field K] {n : ℕ}

def segment (T : Fin n → Box d K) (i : Fin (n+1)) :=
  ((List.ofFn T).take i.val).prod

theorem segment_start (T : Fin n → Box d K) : segment T 0 = 1 := by
  simp [segment]

theorem segment_next (T : Fin n → Box d K) (i : Fin n) :
    segment T i.succ = segment T i.castSucc * T i := by
  unfold segment
  rw [Fin.val_succ,Fin.val_castSucc,List.take_succ_eq_append_getElem (by simp)]
  simp

theorem segment_last (T : Fin n → Box d K) :
    segment T (Fin.last _) = (List.ofFn T).prod := by
  rw [segment,List.take_of_length_le (by simp)]

def prefixKey (l : Fin (n+1) → Fin b) (Y : Box d K) (T : Fin n → Box d K)
    (i : Fin (n+1)) : Key b d K := (l 0,l i,Y * segment T i)

theorem prefix_enter (l : Fin (n+1) → Fin b) (Y : Box d K) (T : Fin n → Box d K) :
    prefixKey l Y T 0 = (l 0,l 0,Y) := by simp [prefixKey,segment_start]

theorem prefix_step (l : Fin (n+1) → Fin b) (Y : Box d K) (T : Fin n → Box d K)
    (i : Fin n) : attach (prefixKey l Y T i.castSucc) (l i.castSucc,l i.succ,T i) =
      some (prefixKey l Y T i.succ) := by
  simp [prefixKey,attach,multiply,segment_next,Matrix.mul_assoc]

end Prefix
end Holant.Oracle.Transfer
