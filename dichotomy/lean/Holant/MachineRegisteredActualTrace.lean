import Holant.MachineRegisteredMatching
import Holant.MachineRegisteredColumns
import Holant.MachineCycleEmbedding

/-! A wholly registered route with actual local visits has a nonzero
trace on the support of the registered contraction. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.RegisteredCycle
open Tour
open scoped Classical

variable {V U J A K : Type} [Fintype V] [Fintype U] [Fintype J]
  [Fintype A] [DecidableEq A] [Field K] {I : V → Type} {n : ℕ}
  (pin : (Σ v, I v) ≃ End n) (ends : U ⊕ (J × Bool) ≃ End n)
  (site : J → V) (tip : ∀ j, Bool → I (site j))
  (fit : ∀ j b, pin ⟨site j,tip j b⟩ = ends (.inr (j,b)))
  (row : ∀ v, (I v → A) → K)

def CutAt (v : V) (position : Bool → I v) (M : Matrix A A K) : Prop :=
  ∀ x y, (∀ i, (∀ b : Bool, i ≠ position b) → x i = y i) →
    row v x * M (y (position false)) (y (position true)) =
      row v y * M (x (position false)) (x (position true))

include fit in
theorem actual_trace {p : Tour.Path n} (hp : p.Proper) (pair : Fin (p.steps+1) → J)
    (side : Fin (p.steps+1) → Bool)
    (enter : ∀ i, ends (.inr (pair i,side i)) = p.position i)
    (exit : ∀ i, Pairing.flip (ends (.inr (pair i,!(side i)))) = p.position (finRotate _ i))
    (M : Fin (p.steps+1) → Matrix A A K)
    (cut : ∀ i, CutAt row (site (pair i)) (fun b => tip (pair i) (if b then !(side i) else side i)) (M i))
    (live : ∀ i, ∃ a b, M i a b ≠ 0)
    (nonzero : (∑ x : Fin n → A, ∏ v, row v (fun i => x (pin ⟨v,i⟩).1)) ≠ 0) :
    (List.ofFn M).prod.trace ≠ 0 := by
  let qs (i : Fin (p.steps+1)) := site (pair i)
  let ts (i : Fin (p.steps+1)) (b : Bool) := tip (pair i) (if b then !(side i) else side i)
  have distinct := Pairing.wires_injective_of_visits ends hp pair side enter exit
  have read (i : Fin (p.steps+1)) (b : Bool) :
      pin ⟨qs i,ts i b⟩ = cycleEnd p.position (i,b) := by
    cases b
    · exact (fit (pair i) (side i)).trans (enter i)
    · change pin ⟨site (pair i),tip (pair i) (!(side i))⟩ = Pairing.flip (p.position (finRotate _ i))
      rw [fit,← exit i,Pairing.flip_flip]
  refine trace_ne_zero_of_cuts pin.toEmbedding p.position distinct qs ts read row M ?_ live nonzero
  intro v j
  obtain ⟨i,hi⟩ := j
  cases hi
  exact cut i

include fit in
theorem actual_trace_onWires {n' : ℕ} (e : Fin n ↪o Fin n') {p : Tour.Path n'} (hp : p.Proper)
    (pair : Fin (p.steps+1) → J) (side : Fin (p.steps+1) → Bool)
    (enter : ∀ i, End.onWires e (ends (.inr (pair i,side i))) = p.position i)
    (exit : ∀ i, End.onWires e (Pairing.flip (ends (.inr (pair i,!(side i))))) =
      p.position (finRotate _ i))
    (M : Fin (p.steps+1) → Matrix A A K)
    (cut : ∀ i, CutAt row (site (pair i)) (fun b => tip (pair i) (if b then !(side i) else side i)) (M i))
    (live : ∀ i, ∃ a b, M i a b ≠ 0)
    (nonzero : (∑ x : Fin n → A, ∏ v, row v (fun i => x (pin ⟨v,i⟩).1)) ≠ 0) :
    (List.ofFn M).prod.trace ≠ 0 := by
  let q : Tour.Path n := ⟨p.steps,fun i => ends (.inr (pair i,side i))⟩
  have he : q.onWires e = p := by
    cases p with
    | mk steps position => exact congrArg (Tour.Path.mk steps) (funext enter)
  have hq : q.Proper := (q.onWires_proper e).mp (he.symm ▸ hp)
  refine actual_trace pin ends site tip fit row hq pair side (fun _ => rfl) (fun i => ?_) M cut live nonzero
  exact End.onWires_injective e ((exit i).trans (enter (finRotate _ i)).symm)

/-! A pure transition carries a nonzero matrix because its product
with the inverse is the nonzero endpoint projector. -/
omit [Fintype V] [Fintype U] [Fintype J] [DecidableEq A] in
theorem live_of_step {P Q M : Matrix A A K} {T : ClassicalSum.Cycle.MapOn A K} {pure : Prop}
    (h : ClassicalSum.Cycle.Transition.Step P Q M T pure) (hp : pure) : ∃ a b, M a b ≠ 0 := by
  obtain ⟨N,hMN,_⟩ := h.pure hp
  by_contra! z
  exact h.start.unit (by rw [← hMN.right,show M = 0 from Matrix.ext z,Matrix.zero_mul,Matrix.trace_zero])

end Holant.Oracle.Transfer.RegisteredCycle
