import Holant.MachineTransitionWidth
import Holant.MachineTransitionVisits

/-!
# Transport of bounded width

The relation on transfer maps needs only to respect multiplication
and to be functional from source to target. It may combine a
coordinate change with reduction at a place. Different source labels
are allowed to have the same target image.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
variable {X Y K L : Type} {n b d w : ℕ}

def Transferred (r : Box d K → Box d L → Prop) (u : Key b d K) (v : Key b d L) :=
  u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ r u.2.2 v.2.2

variable [Field K] [Field L]

structure Descent (r : Fin (n+2) → Key b d K → Key b d L → Prop) (A : Visits X b d K n)
    (B : Visits Y b d L n) : Prop where
  labels : ∀ {i u v}, r i u v → u.1 = v.1 ∧ u.2.1 = v.2.1
  functional : ∀ {i u v w}, r i u v → r i u w → v = w
  initial : ∀ v ∈ B.initial, ∃ u ∈ A.initial, r 0 u v
  next : ∀ (j : Fin (n+1)) {u v}, r j.castSucc u v → ∀ w ∈ B.options j, v.2.1 = w.1 →
    ∃ a ∈ A.options j, u.2.1 = a.1 ∧ r j.succ (multiply u a) (multiply v w)

namespace Descent
variable {r : Fin (n+2) → Key b d K → Key b d L → Prop} {A : Visits X b d K n} {B : Visits Y b d L n}
variable (h : Descent r A B)
include h

theorem lifts {i : Fin (B.schedule.steps+1)} {v : Key b d L} (a : B.schedule.Reaches i v) :
    ∃ u, A.schedule.Reaches i u ∧ r i u v := by
  induction a with
  | start e =>
    obtain ⟨u,g,o⟩ := h.initial _ e
    exact ⟨u,.start g,o⟩
  | @next j v w _ e g ih =>
    obtain ⟨u,t,c⟩ := ih
    obtain ⟨a,k,e₀,z⟩ := h.next j c w e g
    exact ⟨multiply u a,t.next k e₀,z⟩

variable [DecidableEq K] [DecidableEq L]

theorem image (i : Fin (n+2)) (a : Fin b × Fin b) (j : B.schedule.At i a) :
    ∃ k : A.schedule.At i a, r i (A.schedule.key i k.val) (B.schedule.key i j.val) := by
  obtain ⟨u,t,o⟩ := h.lifts (B.schedule.reaches i j.val)
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((A.schedule.reaches_iff i u).mp t)
  have e : A.schedule.key i k = u := hk
  subst u
  exact ⟨⟨k,(Prod.ext (h.labels o).1 (h.labels o).2).trans j.property⟩,o⟩

theorem card (i : Fin (n+2)) (a : Fin b × Fin b) :
    Fintype.card (B.schedule.At i a) ≤ Fintype.card (A.schedule.At i a) := by
  choose f hf using h.image i a
  apply Fintype.card_le_of_injective f
  intro j k e
  apply Subtype.ext
  apply B.schedule.run.unique i
  have z := hf j
  rw [e] at z
  exact h.functional z (hf k)

theorem width (hw : ∀ i a, Fintype.card (A.schedule.At i a) ≤ w) (i : Fin (n+2)) :
    (B.schedule.run.names i).length ≤ b*b*w :=
  B.schedule.width i fun a => (h.card i a).trans (hw i a)

theorem total (i : Fin (n+2)) :
    (B.schedule.run.names i).length ≤ (A.schedule.run.names i).length := by
  have p (j : B.schedule.Label i) : ∃ k : A.schedule.Label i,
      r i (A.schedule.key i k) (B.schedule.key i j) := by
    obtain ⟨k,e⟩ := h.image i _ ⟨j,rfl⟩
    exact ⟨k.val,e⟩
  choose f hf using p
  have t : Function.Injective f := by
    intro j k e
    apply B.schedule.run.unique i
    have z := hf j
    rw [e] at z
    exact h.functional z (hf k)
  simpa only [Schedule.Label,Fintype.card_fin] using Fintype.card_le_of_injective f t

end Descent
end Holant.Oracle.Transfer
