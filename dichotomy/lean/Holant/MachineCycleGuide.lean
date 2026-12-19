import Holant.MachineCyclePath

/-!
# Representative histories

The guide records one local outgoing choice, if a choice exists.
Predictability is a property of the set of legal consecutive choices.
It asks only for the next formal position to be fixed. Successive
endpoint blocks in two histories may differ.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Function

abbrev Station (n b : ℕ) := End n × Fin b
abbrev Ticket (n b : ℕ) := Fin n × Fin b × Fin n

structure Guide (n b : ℕ) where
  go : Station n b → Option (Station n b)

namespace Guide
variable {n b : ℕ} (G : Guide n b)

def step (t : Option (Station n b)) := t.bind G.go
def visit (s : Station n b) (k : ℕ) := G.step^[k] (some s)

theorem visit_zero (s) : G.visit s 0 = some s := rfl
theorem visit_succ (s) (k) : G.visit s (k+1) = (G.visit s k).bind G.go :=
  iterate_succ_apply' _ _ _

def origin (t : Ticket n b) : Station n b := ((t.1,false),t.2.1)
def place (t : Ticket n b) (k : ℕ) := ((G.visit (origin t) k).getD (origin t)).1

def proposal (t : Ticket n b) : Path n where
  steps := t.2.2.val
  position i := G.place t i.val

theorem starts (t : Ticket n b) : (G.proposal t).position 0 = (t.1,false) := rfl

def Good (t : Ticket n b) : Prop :=
  (G.visit (origin t) (t.2.2.val+1)).map Prod.fst = some (t.1,false) ∧ (G.proposal t).Proper

def Permits (p : Path n) : Prop := ∀ i, ∃ s t,
  G.go s = some t ∧ s.1 = p.position i ∧ t.1 = p.position (finRotate _ i)

theorem intermediate {s : Station n b} {m k : ℕ} (e : (G.visit s m).isSome)
    (h : k < m) : ∃ u v, G.visit s k = some u ∧ G.go u = some v ∧ G.visit s (k+1) = some v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [visit_succ] at e
    cases a : G.visit s m with
    | none => simp [a] at e
    | some u =>
      by_cases t : k = m
      · subst k
        have l : (G.go u).isSome := by simpa [a] using e
        obtain ⟨v,b⟩ := Option.isSome_iff_exists.mp l
        exact ⟨u,v,a,b,by rw [visit_succ,a]; exact b⟩
      · exact ih (by simp [a]) (by omega)

theorem permits {t : Ticket n b} (h : G.Good t) : G.Permits (G.proposal t) := by
  intro i
  have h1 := h.1
  have a : (G.visit (origin t) (t.2.2.val+1)).isSome := by
    simpa using congrArg Option.isSome h1
  let k : Fin (t.2.2.val+1) := i
  obtain ⟨u,v,hu,hv,e⟩ := G.intermediate a k.isLt
  refine ⟨u,v,hv,?_,?_⟩
  · change u.1 = G.place t k.val
    simp [place,hu]
  · change v.1 = G.place t (finRotate _ k).val
    obtain ⟨k,hk⟩ := k
    by_cases r : k < t.2.2.val
    · rw [finRotate_of_lt r]
      exact (show G.place t (k+1) = v.1 by unfold place; rw [e]; rfl).symm
    · have g : k = t.2.2.val := by omega
      subst k
      rw [finRotate_last']
      exact Option.some.inj ((congrArg (Option.map Prod.fst) e).symm.trans h1)

end Guide
end Holant.Oracle.Tour
