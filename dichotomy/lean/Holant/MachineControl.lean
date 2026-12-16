import Holant.MachineCode

/-!
# Structured control for the stack compiler

The start of a sequential composition is obtained by rewiring labels.
A case distinction takes one read. A loop performs one read at every
iteration and a final read when the guard stack is exhausted.
-/

set_option autoImplicit false

namespace Holant.Oracle.Program

variable {ε : Bool} {A : Answer} {P Q : Program ε} {s t u : Store} {k m : ℕ}

def skip : Program ε where
  Label := Empty
  finite := inferInstance
  start := none
  code := Empty.elim

def single (op : Op ε (Option Unit)) : Program ε where
  Label := Unit
  finite := inferInstance
  start := some ()
  code _ := op

def push (i : ℕ) (b : Bool) : Program ε := single (.push i b none)
def pop (i : ℕ) : Program ε := single (.pop i none)
def query (i : ℕ) : Program true := single (.query rfl i none)

theorem run_skip (s : Store) : (skip (ε := ε)).Run A s s 0 := .nil

theorem run_single {op : Op ε (Option Unit)} (h : op.fire A s = (k,none,t)) :
    (single op).Run A s t k :=
  Path.step (P := single op) (A := A) (l := ()) (s := s) (c := k) (k := 0) h .nil

theorem run_push (s : Store) (i : ℕ) (b : Bool) :
    (push (ε := ε) i b).Run A s (s.put i (b :: s i)) 1 :=
  run_single rfl

theorem run_pop (s : Store) (i : ℕ) :
    (pop (ε := ε) i).Run A s (s.put i (s i).tail) 1 :=
  run_single rfl

theorem run_query (s : Store) (i : ℕ) :
    (query i).Run A s (s.put i (A (s i))) ((A (s i)).length+1) :=
  run_single rfl

def seq (P Q : Program ε) : Program ε where
  Label := P.Label ⊕ Q.Label
  finite := inferInstance
  start := redirect Sum.inl (redirect Sum.inr none Q.start) P.start
  code
    | .inl l => (P.code l).map (redirect Sum.inl (redirect Sum.inr none Q.start))
    | .inr l => (Q.code l).map (redirect Sum.inr none)

theorem Run.seq (hp : P.Run A s t k) (hq : Q.Run A t u m) :
    (P.seq Q).Run A s u (k+m) := by
  have h₁ := hp.relocate (P.seq Q) Sum.inl (redirect Sum.inr none Q.start) (fun _ => rfl)
  have h₂ := hq.relocate (P.seq Q) Sum.inr none (fun _ => rfl)
  exact h₁.trans h₂

/-- Dispatch on the head without modifying the selected stack. -/
def branch (i : ℕ) (body : Option Bool → Program ε) : Program ε where
  Label := Option ((b : Option Bool) × (body b).Label)
  finite := inferInstance
  start := some none
  code
    | none => .test i (fun b =>
        redirect (fun l => some ⟨b,l⟩) none (body b).start)
    | some ⟨b,l⟩ => ((body b).code l).map (redirect (fun r => some ⟨b,r⟩) none)

theorem run_branch (i : ℕ) (body : Option Bool → Program ε) {b : Option Bool}
    (hb : (s i).head? = b) (h : (body b).Run A s t k) :
    (branch i body).Run A s t (1+k) := by
  subst b
  have h' := h.relocate (branch i body) (fun l => some ⟨(s i).head?,l⟩) none (fun _ => rfl)
  exact Path.step (P := branch i body) (A := A) (l := none) (s := s) (c := 1) rfl h'

/-- Repeat until the guard stack is empty. The body decides when to pop. -/
def loop (i : ℕ) (body : Bool → Program ε) : Program ε where
  Label := Option ((b : Bool) × (body b).Label)
  finite := inferInstance
  start := some none
  code
    | none => .test i (fun
        | none => none
        | some b => redirect (fun l => some ⟨b,l⟩) (some none) (body b).start)
    | some ⟨b,l⟩ => ((body b).code l).map (redirect (fun r => some ⟨b,r⟩) (some none))

theorem loop_done (i : ℕ) (body : Bool → Program ε) (h : s i = []) :
    (loop i body).Run A s s 1 := by
  refine Path.step (P := loop i body) (A := A) (l := none) (s := s) (c := 1) (k := 0) ?_ .nil
  simp [loop,Op.fire,h]

theorem loop_more (i : ℕ) (body : Bool → Program ε) {b : Bool}
    (hb : (s i).head? = some b) (first : (body b).Run A s t k)
    (rest : (loop i body).Run A t u m) : (loop i body).Run A s u (1+(k+m)) := by
  have h := first.relocate (loop i body) (fun l => some ⟨b,l⟩) (some none) (fun _ => rfl)
  refine Path.step (P := loop i body) (A := A) (l := none) (s := s) (c := 1) ?_ (h.trans rest)
  simp [loop,Op.fire,hb]

end Holant.Oracle.Program

