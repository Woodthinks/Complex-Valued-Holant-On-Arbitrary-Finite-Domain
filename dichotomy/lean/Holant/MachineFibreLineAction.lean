import Holant.MachineRelaySearch
import Holant.MachineRelayDescent
import Holant.MachineTransitionQuery
import Holant.MachineTransition

/-! A transition box acts backwards on matrix entries. Reading its reversed
indices transports one projector from the entrance to the exit. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Chart
open scoped Classical

variable {D K : Type} [Field K] {n : ℕ}

def lineSide (side : Bool) (P : Relay.Label D K) : Relay.Label D K :=
  if side then P.submatrix Prod.swap Prod.swap else P

def reverseAction (B : Box n K) (P : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ∑ v : Fin n × Fin n,B (v.2,v.1) (j,i) * P v.1 v.2

theorem reverseAction_C (M N P : Matrix (Fin n) (Fin n) K) :
    reverseAction (C M N) P = N * P * M := by
  ext i j
  simp only [reverseAction,C,conjugation,Matrix.of_apply,Fintype.sum_prod_type,
    Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ac_rfl

def lineAction (e : Fin n ≃ D × D) (s t : Bool) (B : Box n K) (P : Relay.Label D K) :
    Relay.Label D K :=
  lineSide t ((reverseAction B ((lineSide s P).submatrix e e)).submatrix e.symm e.symm)

theorem lineAction_map {L : Type} [Field L] (φ : K →+* L)
    (e : Fin n ≃ D × D) (s t : Bool) (B : Box n K) (P : Relay.Label D K) :
    (lineAction e s t B P).map φ = lineAction e s t (B.map φ) (P.map φ) := by
  ext i j
  cases s <;> cases t <;>
    simp only [lineAction,lineSide,Bool.false_eq_true,ite_false,ite_true,reverseAction,Matrix.map_apply,
      Matrix.submatrix_apply,Matrix.of_apply,map_sum,map_mul]

variable {X : Type} {enc : X → Word} {J : X → Type} [∀ x,Field (J x)]
    {l : Index J} {p : ∀ x,Relay.Label D (J x)}

omit [(x : X) → Field (J x)] in
theorem lineSide_read {s : X → Bool} (hs : Tests enc s) (hp : MatRead enc l p) :
    MatRead enc l (fun x => lineSide (s x) (p x)) :=
  fun i j => (Index.Item.choose (hs.map (· = true)) (hp i.swap j.swap) (hp i j)).cong
    (fun x => by cases h : s x <;> simp [lineSide,h])

theorem lineAction_read {b : ℕ} {z : ∀ x,Key b n (J x)}
    (ops : l.RingOps false (fun _ => True) enc) (e : Fin n ≃ D × D)
    {s t : X → Bool} (hs : Tests enc s) (ht : Tests enc t)
    (hz : Keys enc l z) (hp : MatRead enc l p) :
    MatRead enc l (fun x => lineAction e (s x) (t x) (z x).2.2 (p x)) := by
  apply lineSide_read ht
  intro i j
  let input := lineSide_read hs hp
  change l.Item false (fun _ => True) enc (fun x => ∑ v : Fin n × Fin n,
    (z x).2.2 (v.2,v.1) (e.symm j,e.symm i) * lineSide (s x) (p x) (e v.1) (e v.2))
  apply ops.sum_fixed
  intro v
  have box := enterBox (e:=l) (M:=fun x => (z x).2.2) (i:=fun _ => v.2) (j:=fun _ => v.1)
    (k:=fun _ => e.symm j) (l:=fun _ => e.symm i) hz.snd.snd
    (.const _ _) (.const _ _) (.const _ _) (.const _ _)
  exact ops.mul box (input (e v.1) (e v.2))

end Holant.Oracle.Transfer
