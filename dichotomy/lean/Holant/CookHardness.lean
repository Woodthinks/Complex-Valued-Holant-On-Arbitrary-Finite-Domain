import Holant.CookSimulation
import Holant.CookEncoding

/-!
# A parsimonious polynomial-time reduction to circuit counting

A verifier is fixed when its reduction is constructed. Each gate template
is therefore a constant word. The code below emits every gate of every
layer with the proved repetition combinators. The witness variables remain
the circuit's only free variables. The final query includes the cost of
its binary answer.
-/

set_option autoImplicit false

namespace Holant.Cook
open Oracle
open Holant.Encoding (push pack unary vector)

variable {ε : Bool} {ok : Answer → Prop}

theorem unary_input : Builds ε ok id (fun x : Word => unary x.length) := by
  apply (Builds.substitution id (ε := ε) (ok := ok) (fun _ => [true])).congr
  intro x
  unfold unary
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [id_eq] at ih
    simp [List.replicate_succ,ih]

variable (v : Verifier)

theorem capacity_program : Builds ε ok id (fun x => unary (capacity v x)) := by
  have h := ((unary_input (ε := ε) (ok := ok)).append
    (Builds.unary_clock id v.length true)).append (Builds.unary_clock id v.time true)
  apply h.congr
  intro x
  simp only [capacity,unary,List.replicate_add,id_eq]

theorem bank_program (i : v.machine.Index) :
    Builds ε ok id (fun x : Word =>
      fields literal (bankInputs v.machine x (v.length.eval x.length) i)) := by
  by_cases hi : i.val = 1
  · apply (Builds.substitution id (ε := ε) (ok := ok)
      (fun b => push (literal (some b)) [])).congr
    intro x
    simp only [id_eq,bankInputs,hi,ite_true,fields,List.map_map,pack_map,Function.comp_apply]
  by_cases hw : i.val = 2
  · apply (Builds.repeated_fields v.length
      (Builds.const (ε := ε) (ok := ok) (id : Word → Word) (literal none))).congr
    intro x
    simp [bankInputs,hw,fields]
  · apply (Builds.const (ε := ε) (ok := ok) id []).congr
    intro x
    simp [bankInputs,hi,hw,fields,pack]

/-- Build the complete layer, with a separate record for every cell. -/
theorem layer_program :
    Builds ε ok id (fun x => layerCode (layer v.machine (capacity v x))) := by
  let M := v.machine
  let shared : Fin (M.states+1) → Gate (M.states+1) (M.extra+3) :=
    fun j => table fun w => oneHot (nextState M w) j
  let localGate (i : M.Index) := pairCode gateCode gateCode
    (table (fun w => (nextCell M i w).1),table (fun w => (nextCell M i w).2))
  have h : ∀ i : M.Index, Builds ε ok id (fun x =>
      vector (fun _ : Fin (capacity v x) => localGate i)) := by
    intro i
    exact Builds.vector_repeat (n := capacity v) (fun x => by simp [unary])
      (capacity_program v) (Builds.const id (localGate i))
  have hd := Builds.vectorize
    (fun x i => vector (fun _ : Fin (capacity v x) => localGate i)) h
  exact (Builds.const id (tuple gateCode shared)).field hd

theorem net_program :
    Builds ε ok id (fun x => netCode
      (unroll v.machine x (v.length.eval x.length) (v.time.eval x.length) (capacity v x))) := by
  have h := Builds.vectorize
    (fun x i => fields literal (bankInputs v.machine x (v.length.eval x.length) i))
    (bank_program (ε := ε) (ok := ok) v)
  have layers := Builds.repeated_fields v.time (layer_program (ε := ε) (ok := ok) v)
  have e := (Builds.const id (tuple bit (oneHot v.machine.start))).field
    (h.field (layers.field (Builds.const id (gateCode (table (answer v.machine))))))
  apply e.congr
  intro x
  simp only [netCode,unroll,tuple,fields,List.map_replicate,id_eq]

/-- Uniform construction from the input alone. No certificate is read. -/
theorem compile_program : Builds ε ok id (fun x => encode (compile v x)) :=
  (Builds.const id (unary (v.machine.states+1))).field
    ((Builds.const id (unary (v.machine.extra+3))).field
      ((capacity_program v).field ((Builds.unary_clock id v.length true).field (net_program v))))

theorem compile_inFP : InFP id (fun x => encode (compile v x)) :=
  Builds.inFP (compile_program (ε := false) (ok := fun _ => True) v) trivial

theorem answer_length :
    PolyCost (fun x : Word => x.length) (fun x => (target (compile v x)).length) := by
  have h : PolyCost (fun x : Word => x.length) (fun x => v.length.eval x.length) :=
    ⟨v.length,fun _ => le_rfl⟩
  refine (h.add (PolyCost.const _ 1)).smaller ?_
  intro x
  rw [target_compile]
  exact count_length v x

/-- A counting algorithm on valid circuit encodings yields reductions
for all verifier counts, uniformly for every completion of its oracle. -/
theorem reduce_via {X : Type} {e t : X → Word}
    (solve : Builds true (Matches e t) encode target) :
    Reduces (fun x => (count v x).bits) e t := by
  have h := (compile_program (ε := true) (ok := Matches e t) v).compose
    (solve.pullback (compile v))
  exact (h.congr (target_compile v)).reduces

theorem hard_of_solver {X : Type} {e t : X → Word} (valid : ∃ A, Matches e t A)
    (solve : Builds true (Matches e t) encode target) : Hard e t := by
  refine ⟨valid,?_⟩
  rintro f ⟨u,hf⟩
  rw [funext hf]
  exact reduce_via u solve

theorem query_program :
    Builds true (Matches encode target) id (fun x => (count v x).bits) := by
  have h := Builds.query (code := encode) (answer := target)
    (compile v) (compile_program v) (answer_length v)
  exact h.congr (target_compile v)

/-- Counting satisfying assignments of the explicit layered Boolean
circuits is #P-hard in the multi-stack model of Oracle.lean. -/
theorem hard : Hard encode target := by
  refine ⟨valid,?_⟩
  rintro f ⟨u,hf⟩
  rw [funext hf]
  exact (query_program u).reduces

end Holant.Cook

