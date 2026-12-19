import Holant.MachineTransitionErasure

/-!
# Equivalence of prefix alphabets under faithful reduction

Bidirectional descent gives one bijection at each prefix. Whenever
the chosen local matrices agree under this relation, start predicates
and successor predicates are preserved. Terminal predicates concern
the actual residue trace and are kept separate.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
variable {X Y K L : Type} {n b d : ℕ}
variable [Field K] [Field L] [DecidableEq K] [DecidableEq L]

namespace Descent
variable {r : Fin (n+2) → Key b d K → Key b d L → Prop}
variable {A : Visits X b d K n} {B : Visits Y b d L n}
variable (h : Descent r A B) (g : Descent (fun i v u => r i u v) B A)

include h in
theorem pullback (i : Fin (n+2)) (j : B.schedule.Label i) :
    ∃ k : A.schedule.Label i, r i (A.schedule.key i k) (B.schedule.key i j) := by
  obtain ⟨k,e⟩ := h.image i _ ⟨j,rfl⟩
  exact ⟨k.val,e⟩

def link (h : Descent r A B) (g : Descent (fun i v u => r i u v) B A)
    (i : Fin (n+2)) : A.schedule.Label i ≃ B.schedule.Label i where
  toFun k := Classical.choose (g.pullback i k)
  invFun j := Classical.choose (h.pullback i j)
  left_inv k := by
    apply A.schedule.run.unique i
    exact g.functional (Classical.choose_spec (h.pullback i _))
      (Classical.choose_spec (g.pullback i k))
  right_inv j := by
    apply B.schedule.run.unique i
    exact h.functional (Classical.choose_spec (g.pullback i _))
      (Classical.choose_spec (h.pullback i j))

include h g

theorem linked (i : Fin (n+2)) (k : A.schedule.Label i) :
    r i (A.schedule.key i k) (B.schedule.key i (h.link g i k)) :=
  Classical.choose_spec (g.pullback i k)

theorem labels_iff (i : Fin (n+2)) (k : A.schedule.Label i) (j : B.schedule.Label i) :
    r i (A.schedule.key i k) (B.schedule.key i j) ↔ h.link g i k = j := by
  refine ⟨fun e => B.schedule.run.unique i (h.functional (h.linked g i k) e),?_⟩
  rintro rfl
  exact h.linked g i k

theorem same (i : Fin (n+2)) {u v} (e : Option.Rel (r i) u v) (k : A.schedule.Label i) :
    u = some (A.schedule.key i k) ↔ v = some (B.schedule.key i (h.link g i k)) := by
  cases e with
  | none => simp
  | some a =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.functional a (h.linked g i k)
    · rintro rfl
      exact g.functional a (h.linked g i k)

theorem start {x : X} {y : Y} (a : Option.Rel (r 0) (A.enter x) (B.enter y))
    (k : A.schedule.Label 0) :
    A.schedule.run.test.start x k = B.schedule.run.test.start y (h.link g 0 k) :=
  decide_eq_decide.mpr (h.same g 0 a k)

theorem next_step {x : X} {y : Y} (i : Fin (n+1))
    (k : A.schedule.Label i.castSucc) (j : A.schedule.Label i.succ)
    (a : ∀ u v, r i.castSucc u v → Option.Rel (r i.succ)
      ((A.action i x).bind (attach u)) ((B.action i y).bind (attach v))) :
    A.schedule.run.test.transition i x k j =
      B.schedule.run.test.transition i y (h.link g i.castSucc k) (h.link g i.succ j) :=
  decide_eq_decide.mpr (h.same g _ (a _ _ (h.linked g _ k)) j)

end Descent
end Holant.Oracle.Transfer
