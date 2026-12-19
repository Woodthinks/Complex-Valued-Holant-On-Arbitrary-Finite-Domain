import Holant.MachineTransitionSchedule

/-!
# Width and histories of a matrix-valued schedule

The factor for the two endpoint labels is separate from the bound
on the number of maps at a fixed pair of labels. Both bounds survive
a change of coordinates or scalar reduction, even when several
formerly distinct keys coalesce.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open ClassicalSum.Cycle Routing

variable {X K : Type} {n d b : ℕ} [Field K] [DecidableEq K]

namespace Schedule
variable (S : Schedule X b d K)
abbrev Label (i : Fin (S.steps+1)) := Fin (S.run.names i).length
def key (i : Fin (S.steps+1)) (k : S.Label i) := S.run.key i k

def endpoints (i : Fin (S.steps+1)) (k : S.Label i) :=
  ((S.key i k).1,(S.key i k).2.1)

abbrev At (i : Fin (S.steps+1)) (a : Fin b × Fin b) := {k : S.Label i // S.endpoints i k = a}

def maps (i : Fin (S.steps+1)) (a : Fin b × Fin b) (k : S.At i a) :=
  (S.key i k.val).2.2

theorem injective (i : Fin (S.steps+1)) (a : Fin b × Fin b) :
    Function.Injective (S.maps i a) := by
  intro j k e
  have q := j.property.trans k.property.symm
  obtain ⟨g,h⟩ := Prod.mk.inj q
  exact Subtype.ext (S.run.unique i (Prod.ext g (Prod.ext h e)))

theorem width (i : Fin (S.steps+1))
    (h : ∀ a, Fintype.card (S.At i a) ≤ n) : (S.run.names i).length ≤ b*b*n := by
  have a := Fintype.card_congr (Equiv.sigmaFiberEquiv (S.endpoints i))
  rw [Fintype.card_sigma,Fintype.card_fin] at a
  rw [← a]
  calc
    _ ≤ ∑ _ : Fin b × Fin b, n := Finset.sum_le_sum fun s _ => h s
    _ = _ := by simp

inductive Reaches : Fin (S.steps+1) → Key b d K → Prop where
  | start {k} : k ∈ S.initial → Reaches 0 k
  | next {i : Fin S.steps} {u v} : Reaches i.castSucc u → v ∈ S.options i →
      u.2.1 = v.1 → Reaches i.succ (multiply u v)

theorem reaches_iff (i : Fin (S.steps+1)) (k : Key b d K) :
    S.Reaches i k ↔ k ∈ S.run.names i := by
  constructor
  · intro h
    induction h with
    | start t => exact List.mem_dedup.mpr t
    | @next j u v _ t e ih =>
      have q : S.run.names j.succ =
          ((S.run.names j.castSucc).flatMap (fun u => (S.options j).filterMap (attach u))).dedup :=
        S.run.names_next j
      rw [q,List.mem_dedup,List.mem_flatMap]
      exact ⟨u,ih,List.mem_filterMap.mpr ⟨v,t,ite_eq_left e⟩⟩
  · induction i using Fin.induction generalizing k with
    | zero =>
      exact fun t => Reaches.start (List.mem_dedup.mp t)
    | succ j ih =>
      have q : S.run.names j.succ =
          ((S.run.names j.castSucc).flatMap (fun u => (S.options j).filterMap (attach u))).dedup :=
        S.run.names_next j
      rw [q,List.mem_dedup,List.mem_flatMap]
      rintro ⟨u,hu,ht⟩
      obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp ht
      unfold attach at e
      split at e
      · next b => cases Option.some.inj e; exact (ih u hu).next hv b
      · contradiction

theorem reaches (i : Fin (S.steps+1)) (j : S.Label i) : S.Reaches i (S.key i j) :=
  (S.reaches_iff i _).mpr (List.get_mem _ j)

end Schedule
end Holant.Oracle.Transfer
