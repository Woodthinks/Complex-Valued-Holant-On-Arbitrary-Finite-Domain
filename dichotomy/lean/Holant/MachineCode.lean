import Holant.Oracle
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A compiler for composable stack programs

A label is an element of a fixed finite type. A missing label returns to
the continuation. The natural numbers used as stack names are symbolic.
The compiler bounds all of them from the finite instruction table and
emits a machine with finitely many stacks. Relocation preserves the exact
number of steps, including the cost of the answers to queries.
-/

set_option autoImplicit false

namespace Holant.Oracle

abbrev Store := ℕ → Word

namespace Store

def put (s : Store) (i : ℕ) (v : Word) : Store := fun j => if j = i then v else s j
def initial (x : Word) : Store := fun i => if i = 1 then x else []

variable {s : Store} {i j : ℕ} {u v : Word}

@[simp] theorem here : s.put i v i = v := by simp [put]
@[simp] theorem away (h : j ≠ i) : s.put i v j = s j := by simp [put,h]
@[simp] theorem same : s.put i (s i) = s := by
  funext j
  by_cases h : j = i <;> simp [h]
@[simp] theorem put_put : (s.put i u).put i v = s.put i v := by
  funext j
  by_cases h : j = i <;> simp [h]
theorem commute (h : i ≠ j) : (s.put i u).put j v = (s.put j v).put i u := by
  funext k
  by_cases a : k = i
  · simp [a,h]
  · by_cases b : k = j <;> simp [a,b,h.symm]
end Store

/-- A single nonhalting instruction with an abstract successor type. -/
inductive Op (enabled : Bool) (L : Type) where
  | push (i : ℕ) (b : Bool) (next : L)
  | pop (i : ℕ) (next : L)
  | test (i : ℕ) (branch : Option Bool → L)
  | query (permit : enabled = true) (i : ℕ) (next : L)

namespace Op
variable {ε : Bool} {L H : Type}

def index : Op ε L → ℕ
  | .push i _ _ | .pop i _ | .test i _ | .query _ i _ => i

def map (g : L → H) : Op ε L → Op ε H
  | .push i b l => .push i b (g l)
  | .pop i l => .pop i (g l)
  | .test i br => .test i (g ∘ br)
  | .query p i l => .query p i (g l)

def fire (A : Answer) (s : Store) : Op ε L → ℕ × L × Store
  | .push i b l => (1,l,s.put i (b :: s i))
  | .pop i l => (1,l,s.put i (s i).tail)
  | .test i br => (1,br (s i).head?,s)
  | .query _ i l => ((A (s i)).length + 1,l,s.put i (A (s i)))

theorem map_fire (g : L → H) (A : Answer) (s : Store) (op : Op ε L) :
    (op.map g).fire A s = (Prod.map id (Prod.map g id)) (op.fire A s) := by
  cases op <;> rfl

end Op

structure Program (enabled : Bool) where
  Label : Type
  finite : Fintype Label
  start : Option Label
  code : Label → Op enabled (Option Label)

attribute [instance] Program.finite

namespace Program
variable {ε : Bool} {A : Answer} {P Q : Program ε}

/-- A path may end inside a larger program. -/
inductive Path (P : Program ε) (A : Answer) :
    Option P.Label → Store → Option P.Label → Store → ℕ → Prop where
  | nil {l s} : Path P A l s l s 0
  | step {l : P.Label} {s l' s' c r t k}
      (fire : (P.code l).fire A s = (c,l',s'))
      (rest : Path P A l' s' r t k) : Path P A (some l) s r t (c+k)

def Run (P : Program ε) (A : Answer) (s t : Store) (k : ℕ) : Prop :=
  P.Path A P.start s none t k

variable {l r p : Option P.Label} {s t u : Store} {k m : ℕ}

theorem Path.trans (h : P.Path A l s r t k) (h' : P.Path A r t p u m) :
    P.Path A l s p u (k+m) := by
  induction h with
  | nil => simpa using h'
  | step he _ ih =>
    rw [Nat.add_assoc]
    exact .step he (ih h')

def redirect {X Y : Type} (f : X → Y) (exit : Option Y) :
    Option X → Option Y
  | none => exit
  | some l => some (f l)

/-- A subprogram has its own internal labels and a specified return address. -/
theorem Path.relocate (h : P.Path A l s r t k)
    (Q : Program ε) (f : P.Label → Q.Label) (exit : Option Q.Label)
    (link : ∀ i, Q.code (f i) = (P.code i).map (redirect f exit)) :
    Q.Path A (redirect f exit l) s
      (redirect f exit r) t k := by
  induction h with
  | nil => exact .nil
  | @step i s j s' c r t k he _ ih =>
    refine .step (l := f i) ?_ ih
    rw [link,Op.map_fire,he]
    rfl

theorem Run.relocate (h : P.Run A s t k)
    (Q : Program ε) (f : P.Label → Q.Label) (exit : Option Q.Label)
    (link : ∀ i, Q.code (f i) = (P.code i).map (redirect f exit)) :
    Q.Path A (redirect f exit P.start) s exit t k :=
  Path.relocate h Q f exit link

/-- Explicit state bounds for lowering symbolic stack names. -/
def slots (P : Program ε) (out : ℕ) := out + ∑ i, (P.code i).index

theorem slot_lt (P : Program ε) (out : ℕ) (i : P.Label) :
    (P.code i).index < P.slots out + 3 := by
  have h : (P.code i).index ≤ ∑ j, (P.code j).index :=
    Finset.single_le_sum (f := fun j => (P.code j).index)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold slots
  omega

noncomputable def number (P : Program ε) :
    Option P.Label ≃ Fin (Fintype.card P.Label + 1) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_option])

def output (P : Program ε) (out : ℕ) : Fin (P.slots out + 3) :=
  ⟨out, by unfold slots; omega⟩

def address (P : Program ε) (out : ℕ) (i : P.Label) : Fin (P.slots out + 3) :=
  ⟨(P.code i).index,P.slot_lt out i⟩

noncomputable def translate (P : Program ε) (out : ℕ) (idx : Fin (P.slots out + 3)) :
    Op ε (Option P.Label) →
    Instruction ε (Fin (Fintype.card P.Label + 1)) (Fin (P.slots out + 3))
  | .push _ b l => .push idx b (P.number l)
  | .pop _ l => .pop idx (P.number l)
  | .test _ br => .test idx (P.number (br none)) (P.number (br (some false)))
      (P.number (br (some true)))
  | .query p _ l => .query p idx (P.number l)

noncomputable def compile (P : Program ε) (out : ℕ) : Machine ε where
  states := Fintype.card P.Label
  extra := P.slots out
  start := P.number P.start
  code j := match P.number.symm j with
    | none => .halt (P.output out)
    | some i => P.translate out (P.address out i) (P.code i)

def restrict (P : Program ε) (out : ℕ) (s : Store) : (P.compile out).Memory :=
  fun i => s i.val

theorem restrict_put (P : Program ε) (out : ℕ) (s : Store)
    (v : Word) (j : (P.compile out).Index) :
    (P.compile out).update (P.restrict out s) j v = P.restrict out (s.put j.val v) := by
  funext i
  simp only [Machine.update,restrict,Store.put,Fin.ext_iff]


theorem compile_code (P : Program ε) (out : ℕ) (i : P.Label) :
    (P.compile out).code (P.number (some i)) =
      P.translate out (P.address out i) (P.code i) := by
  simp only [compile,Equiv.symm_apply_apply]

theorem compile_halt (P : Program ε) (out : ℕ) (s : Store) (A : Answer) :
    (P.compile out).step A (P.number none,P.restrict out s) = .inl (s out) := by
  have hc : (P.compile out).code (P.number none) = .halt (P.output out) := by
    simp only [compile,Equiv.symm_apply_apply]
  simp only [Machine.step,hc]
  rfl

private theorem execute (P : Program ε) {l : Option P.Label} (out : ℕ) (i : P.Label) (j : Fin (P.slots out + 3))
    (op : Op ε (Option P.Label)) (hi : j.val = op.index)
    (hc : (P.compile out).code (P.number (some i)) = P.translate out j op)
    {c : ℕ} (h : op.fire A s = (c,l,t)) :
    (P.compile out).step A (P.number (some i),P.restrict out s) =
      .inr (c,P.number l,P.restrict out t) := by
  cases op with
  | push a b n =>
    change j.val = a at hi
    subst a
    cases h
    simp only [Machine.step,hc,translate]
    exact congrArg (fun v => Sum.inr (1,P.number l,v)) (P.restrict_put out s (b :: s j.val) j)
  | pop a n =>
    change j.val = a at hi
    subst a
    cases h
    simp only [Machine.step,hc,translate]
    exact congrArg (fun v => Sum.inr (1,P.number l,v)) (P.restrict_put out s (s j.val).tail j)
  | query perm a n =>
    change j.val = a at hi
    subst a
    cases h
    simp only [Machine.step,hc,translate]
    exact congrArg (fun v => Sum.inr ((A (s j.val)).length + 1,P.number l,v)) (P.restrict_put out s (A (s j.val)) j)
  | test a br =>
    change j.val = a at hi
    subst a
    cases h
    simp only [Machine.step,hc,translate,restrict]
    rcases s j.val with _ | ⟨_|_,w⟩ <;> rfl

theorem compile_step (P : Program ε) {l : Option P.Label} (out : ℕ) {i : P.Label}
    {c : ℕ} (h : (P.code i).fire A s = (c,l,t)) :
    (P.compile out).step A (P.number (some i), P.restrict out s) =
      .inr (c, P.number l, P.restrict out t) :=
  P.execute out i (P.address out i) (P.code i) rfl (P.compile_code out i) h

/-- A block can be followed by an arbitrary terminating continuation. -/
theorem Path.compile (h : P.Path A l s r t k) (out : ℕ) {w : Word}
    (tail : (P.compile out).Runs A (P.number r,P.restrict out t) w m) :
    (P.compile out).Runs A (P.number l,P.restrict out s) w (k+m) := by
  induction h with
  | nil => simpa using tail
  | step fire _ ih =>
    rw [Nat.add_assoc]
    exact .next (P.compile_step out fire) (ih tail)

theorem Run.compile (h : P.Run A s t k) (out : ℕ) :
    (P.compile out).Runs A ((P.compile out).start,P.restrict out s) (t out) k :=
  Path.compile h out (m := 0) (.halt (P.compile_halt out t A))

theorem Run.within {x w : Word} (out : ℕ) (h : P.Run A (Store.initial x) t k)
    (hw : t out = w) (hk : k ≤ m) : (P.compile out).Within A x [] w m := by
  refine ⟨k,hk,?_⟩
  have e : (P.compile out).initial x [] =
      ((P.compile out).start,P.restrict out (Store.initial x)) := by
    simp [Machine.initial]
    rfl
  rw [e,← hw]
  exact h.compile out

end Program
end Holant.Oracle

