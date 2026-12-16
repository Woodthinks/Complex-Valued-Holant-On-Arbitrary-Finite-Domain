import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.TakeDrop

/-!
# Bit complexity for exact Holant evaluation

The machines have finitely many states and binary stacks. Initially stack
one holds the input, stack two holds a verifier's certificate, and all
other stacks are empty. A halting instruction designates an output stack.
Only a machine with the oracle flag enabled can issue a query. Its answer
replaces the query, with one unit of time charged per returned bit in
addition to the cost of the instruction.

The instance type can be a promise domain. One machine and one polynomial
must work for every completion of the oracle off the set of valid codes.
-/

set_option autoImplicit false

namespace Holant.Oracle

abbrev Word := List Bool
abbrev Answer := Word → Word

/-- Fixed polynomial envelopes also specify the exact number of witness bits.
Shorter witnesses can be padded with a prescribed string. -/
structure Bound where
  coeff : ℕ
  degree : ℕ

def Bound.eval (p : Bound) (n : ℕ) := p.coeff * (n + 1) ^ p.degree

/-- A branch can inspect only the top of one stack, or detect its emptiness. -/
inductive Instruction (enabled : Bool) (Q I : Type) where
  | halt (output : I)
  | push (i : I) (bit : Bool) (next : Q)
  | pop (i : I) (next : Q)
  | test (i : I) (empty zero one : Q)
  | query (permit : enabled = true) (i : I) (next : Q)

structure Machine (enabled : Bool) where
  states : ℕ
  extra : ℕ
  start : Fin (states + 1)
  code : Fin (states + 1) → Instruction enabled (Fin (states + 1)) (Fin (extra + 3))

namespace Machine

variable {enabled : Bool} (M : Machine enabled)

abbrev Index := Fin (M.extra + 3)
abbrev Memory := M.Index → Word
abbrev State := Fin (M.states + 1) × M.Memory

def initial (input witness : Word) : M.State :=
  (M.start, fun i => if i.val = 1 then input else if i.val = 2 then witness else [])

def update (s : M.Memory) (i : M.Index) (z : Word) : M.Memory :=
  fun j => if j = i then z else s j

/-- A halted output or a timed transition. Popping an empty stack leaves it empty. -/
def step (A : Answer) (u : M.State) : Word ⊕ (ℕ × M.State) :=
  let s := u.2
  match M.code u.1 with
  | .halt i => .inl (s i)
  | .push i b q => .inr (1, q, M.update s i (b :: s i))
  | .pop i q => .inr (1, q, M.update s i (s i).tail)
  | .test i e z o =>
    let q := match s i with
      | [] => e
      | false :: _ => z
      | true :: _ => o
    .inr (1, q, s)
  | .query _ i q =>
    let reply := A (s i)
    .inr (reply.length + 1, q, M.update s i reply)

/-- A terminating run, with its exact cost. Reading the final stack is free. -/
inductive Runs (A : Answer) : M.State → Word → ℕ → Prop where
  | halt {u y} (h : M.step A u = .inl y) : Runs A u y 0
  | next {u v y c t} (h : M.step A u = .inr (c,v)) (r : Runs A v y t) :
      Runs A u y (c+t)

theorem Runs.deterministic {M : Machine enabled} {A : Answer}
    {u : M.State} {y z : Word} {t s : ℕ}
    (h : M.Runs A u y t) (h' : M.Runs A u z s) : y = z ∧ t = s := by
  induction h generalizing z s with
  | halt h =>
    cases h' with
    | halt e => exact ⟨Sum.inl.inj (h.symm.trans e), rfl⟩
    | next e _ => rw [h] at e; cases e
  | next h _ ih =>
    cases h' with
    | halt e => rw [h] at e; cases e
    | next e r =>
      have he := Sum.inr.inj (h.symm.trans e)
      cases he
      obtain ⟨a,b⟩ := ih r
      exact ⟨a, congrArg (_ + ·) b⟩

def Within (A : Answer) (input witness output : Word) (limit : ℕ) : Prop :=
  ∃ t ≤ limit, M.Runs A (M.initial input witness) output t

theorem Within.unique {M : Machine enabled} {A : Answer} {x w y z : Word} {t s : ℕ}
    (h : M.Within A x w y t) (h' : M.Within A x w z s) : y = z := by
  obtain ⟨_,_,r⟩ := h
  obtain ⟨_,_,r'⟩ := h'
  exact (r.deterministic r').1

end Machine

def blank : Answer := fun _ => []

variable {X : Type}

/-- Ordinary polynomial time, measured in the number of bits in the input code. -/
def InFP (encode target : X → Word) : Prop :=
  ∃ (M : Machine false) (p : Bound), ∀ x,
    M.Within blank (encode x) [] (target x) (p.eval (encode x).length)

/-- A deterministic polynomial-time predicate on words and fixed-length guesses. -/
structure Verifier where
  machine : Machine false
  length : Bound
  time : Bound
  total : ∀ x w : Word, w.length = length.eval x.length →
    ∃ b : Bool, machine.Within blank x w [b] (time.eval x.length)

abbrev Witness (v : Verifier) (x : Word) := Fin (v.length.eval x.length) → Bool

def Accept (v : Verifier) (x : Word) (w : Witness v x) : Prop :=
  v.machine.Within blank x (List.ofFn w) [true] (v.time.eval x.length)

noncomputable def count (v : Verifier) (x : Word) : ℕ := by
  classical
  exact (Finset.univ.filter (Accept v x)).card

/-- The binary output is little-endian, with the empty string for zero. -/
def SharpP (f : Word → Word) : Prop :=
  ∃ v : Verifier, ∀ x, f x = (count v x).bits

def Matches (encode target : X → Word) (A : Answer) : Prop :=
  ∀ x, A (encode x) = target x

/-- Uniform polynomial-time Turing reduction on valid instance codes. -/
def Reduces (f : Word → Word) (encode target : X → Word) : Prop :=
  ∃ (M : Machine true) (p : Bound), ∀ A, Matches encode target A →
    ∀ x, M.Within A x [] (f x) (p.eval x.length)

/-- Requiring a completion rules out hardness by inconsistent input codes. -/
def Hard (encode target : X → Word) : Prop :=
  (∃ A, Matches encode target A) ∧ ∀ f, SharpP f → Reduces f encode target

variable {encode target : X → Word}

theorem InFP.consistent (h : InFP encode target) {x y : X}
    (e : encode x = encode y) : target x = target y := by
  obtain ⟨_,_,hr⟩ := h
  have hx := hr x
  rw [e] at hx
  exact hx.unique (hr y)

theorem Hard.consistent (h : Hard encode target) {x y : X}
    (e : encode x = encode y) : target x = target y := by
  obtain ⟨A,hA⟩ := h.1
  exact (hA x).symm.trans ((congrArg A e).trans (hA y))

/-- A countdown pushes the bits in reverse order, so the final word on
stack zero is read in the original order. -/
def writer (w : Word) : Machine false where
  states := w.length
  extra := 0
  start := ⟨w.length, Nat.lt_succ_self _⟩
  code i := match i with
    | ⟨0,_⟩ => .halt 0
    | ⟨j+1,h⟩ =>
      have hj : j < w.length := Nat.lt_of_succ_lt_succ h
      .push 0 w[j] ⟨j,Nat.lt_succ_of_lt hj⟩

theorem writer_runs (w : Word) (j : ℕ) (hj : j ≤ w.length)
    (s : (writer w).Memory) :
    (writer w).Runs blank (⟨j, Nat.lt_succ_of_le hj⟩,s) (w.take j ++ s 0) j := by
  induction j generalizing s with
  | zero => exact .halt rfl
  | succ j ih =>
    have hlt : j < w.length := hj
    let s' := (writer w).update s 0 (w[j] :: s 0)
    have h := ih (Nat.le_of_succ_le hj) s'
    have he : s' 0 = w[j] :: s 0 := by simp [s', Machine.update]
    rw [he] at h
    rw [List.take_succ_eq_append_getElem hlt, List.append_assoc]
    conv_rhs => rw [Nat.add_comm j 1]
    exact .next (c := 1) rfl h

theorem inFP_const (encode : X → Word) (w : Word) :
    InFP encode (fun _ => w) := by
  refine ⟨writer w, ⟨w.length,0⟩, fun x => ⟨w.length, by simp [Bound.eval], ?_⟩⟩
  let s := ((writer w).initial (encode x) []).2
  have h := writer_runs w w.length le_rfl s
  have h0 : s 0 = [] := rfl
  rw [h0, List.append_nil, List.take_length] at h
  exact h

def echo : Machine false where
  states := 0
  extra := 0
  start := 0
  code _ := .halt 1

theorem inFP_echo (encode : X → Word) : InFP encode encode :=
  ⟨echo,⟨0,0⟩,fun _ => ⟨0,Nat.zero_le _,.halt rfl⟩⟩

theorem has_completion_iff :
    (∃ A, Matches encode target A) ↔ ∀ x y, encode x = encode y → target x = target y := by
  classical
  constructor
  · rintro ⟨A,hA⟩ x y e
    exact (hA x).symm.trans ((congrArg A e).trans (hA y))
  · intro h
    let A : Answer := fun w =>
      if hw : ∃ x, encode x = w then target (Classical.choose hw) else []
    refine ⟨A, fun x => ?_⟩
    have hw : ∃ y, encode y = encode x := ⟨x,rfl⟩
    simp only [A, dite_eq_left hw]
    exact h _ _ (Classical.choose_spec hw)

theorem InFP.has_completion (h : InFP encode target) : ∃ A, Matches encode target A :=
  has_completion_iff.mpr (fun _ _ e => h.consistent e)

/-- A reduction is still valid when the oracle promise is strengthened. -/
theorem Reduces.enlarge {Y : Type} {e t : Y → Word} {f : Word → Word}
    (h : Reduces f encode target)
    (contains : ∀ x, ∃ y, e y = encode x ∧ t y = target x) : Reduces f e t := by
  obtain ⟨M,p,r⟩ := h
  refine ⟨M,p,fun A hA => r A ?_⟩
  intro x
  obtain ⟨y,hy,ht⟩ := contains x
  rw [← hy, hA, ht]

theorem Hard.enlarge {Y : Type} {e t : Y → Word} (h : Hard encode target)
    (valid : ∃ A, Matches e t A)
    (contains : ∀ x, ∃ y, e y = encode x ∧ t y = target x) : Hard e t :=
  ⟨valid,fun f hf => (h.2 f hf).enlarge contains⟩

namespace Machine
variable {enabled : Bool} {M : Machine enabled} {A : Answer}

theorem step_size {u v : M.State} {c n : ℕ}
    (h : M.step A u = .inr (c,v)) (hs : ∀ i, (u.2 i).length ≤ n) :
    ∀ i, (v.2 i).length ≤ n + c := by
  cases hc : M.code u.1 <;>
    simp only [step, hc, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case push i b q =>
    obtain ⟨rfl,rfl⟩ := h
    intro j
    by_cases hj : j = i
    · simp [update,hj,hs i]
    · simpa [update,hj] using Nat.le_succ_of_le (hs j)
  case pop i q =>
    obtain ⟨rfl,rfl⟩ := h
    intro j
    by_cases hj : j = i
    · simp only [update,hj,ite_true,List.length_tail]
      exact Nat.le_succ_of_le ((Nat.sub_le _ _).trans (hs i))
    · simpa [update,hj] using Nat.le_succ_of_le (hs j)
  case test =>
    obtain ⟨rfl,rfl⟩ := h
    exact fun j => Nat.le_succ_of_le (hs j)
  case query permit i q =>
    obtain ⟨rfl,rfl⟩ := h
    intro j
    by_cases hj : j = i
    · simp only [update,hj,ite_true]
      exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
    · simpa [update,hj] using (hs j).trans (Nat.le_add_right _ ((A (u.2 i)).length + 1))

theorem Runs.length_le {u : M.State} {y : Word} {t n : ℕ}
    (h : M.Runs A u y t) (hs : ∀ i, (u.2 i).length ≤ n) : y.length ≤ n + t := by
  induction h generalizing n with
  | @halt u y h =>
    cases hc : M.code u.1 <;>
      simp only [step,hc,Sum.inl.injEq,reduceCtorEq] at h
    all_goals first | contradiction | exact h ▸ hs _
  | next h _ ih =>
    rw [← Nat.add_assoc]
    exact ih (step_size h hs)

theorem Within.length_le {x y : Word} {t : ℕ}
    (h : M.Within A x [] y t) : y.length ≤ x.length + t := by
  obtain ⟨s,hle,hr⟩ := h
  refine (hr.length_le ?_).trans (Nat.add_le_add_left hle x.length)
  intro i
  simp only [initial,ite_self]
  split <;> simp

end Machine

theorem InFP.length_bound (h : InFP encode target) :
    ∃ p : Bound, ∀ x, (target x).length ≤ (encode x).length + p.eval (encode x).length := by
  obtain ⟨_, p, hr⟩ := h
  exact ⟨p, fun x => (hr x).length_le⟩

theorem verdict (v : Verifier) (x : Word) (w : Witness v x) :
    ¬Accept v x w ↔ v.machine.Within blank x (List.ofFn w) [false] (v.time.eval x.length) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := v.total x (List.ofFn w) (by simp)
    cases b with
    | false => exact hb
    | true => exact False.elim (h hb)
  · intro h h'
    have e := h.unique h'
    cases e

theorem count_bound (v : Verifier) (x : Word) : count v x ≤ 2 ^ (v.length.eval x.length) := by
  classical
  unfold count
  refine (Finset.card_le_univ _).trans ?_
  simp [Witness]


theorem count_length (v : Verifier) (x : Word) :
    (count v x).bits.length ≤ v.length.eval x.length + 1 := by
  rw [Nat.size_eq_bits_len, ← Nat.size_pow]
  exact Nat.size_le_size (count_bound v x)

/-- Put a fixed prefix onto the input stack, query once, and return the answer. -/
def ask (tag : Word) : Machine true where
  states := tag.length + 1
  extra := 0
  start := ⟨tag.length + 1, Nat.lt_succ_self _⟩
  code i := match i with
    | ⟨0,_⟩ => .halt 1
    | ⟨1,_⟩ => .query rfl 1 ⟨0,by omega⟩
    | ⟨j+2,h⟩ =>
      have hj : j < tag.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)
      .push 1 tag[j] ⟨j+1,by omega⟩

theorem ask_from (tag : Word) (A : Answer) (j : ℕ) (hj : j ≤ tag.length)
    (s : (ask tag).Memory) :
    (ask tag).Runs A (⟨j+1,Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩,s)
      (A (tag.take j ++ s 1)) (j + ((A (tag.take j ++ s 1)).length + 1)) := by
  induction j generalizing s with
  | zero =>
    conv_rhs => rw [Nat.zero_add]
    let s' := (ask tag).update s 1 (A (s 1))
    exact .next (c := (A (s 1)).length + 1) (v := (⟨0,by simp [ask]⟩,s'))
      (t := 0) rfl (.halt rfl)
  | succ j ih =>
    have hlt : j < tag.length := hj
    let s' := (ask tag).update s 1 (tag[j] :: s 1)
    have h := ih (Nat.le_of_succ_le hj) s'
    have he : s' 1 = tag[j] :: s 1 := by simp [s', Machine.update]
    rw [he] at h
    rw [List.take_succ_eq_append_getElem hlt, List.append_assoc]
    conv_rhs => rw [Nat.add_comm j 1, Nat.add_assoc]
    exact .next (c := 1) rfl h

theorem ask_runs (tag : Word) (A : Answer) (x : Word) :
    (ask tag).Runs A ((ask tag).initial x []) (A (tag ++ x))
      (tag.length + ((A (tag ++ x)).length + 1)) := by
  let s := ((ask tag).initial x []).2
  have h := ask_from tag A tag.length le_rfl s
  have hs : s 1 = x := rfl
  rw [hs, List.take_length] at h
  exact h

theorem Reduces.query (f : Word → Word) (tag : Word) (p : Bound)
    (valid : ∀ x, ∃ a, encode a = tag ++ x ∧ target a = f x)
    (size : ∀ x, tag.length + ((f x).length + 1) ≤ p.eval x.length) :
    Reduces f encode target := by
  refine ⟨ask tag,p,fun A hA x => ⟨_,size x,?_⟩⟩
  obtain ⟨a,e,h⟩ := valid x
  have he : A (tag ++ x) = f x := by rw [← e, hA, h]
  have hr := ask_runs tag A x
  rw [he] at hr
  exact hr

/-- A sufficient hardness criterion. A fixed prefix can depend on the
verifier, while the bound includes the whole binary answer. -/
theorem hard_of_prefix (consistent : ∃ A, Matches encode target A)
    (realize : ∀ v : Verifier, ∃ tag : Word, ∀ x : Word,
      ∃ a, encode a = tag ++ x ∧ target a = (count v x).bits) :
    Hard encode target := by
  refine ⟨consistent, ?_⟩
  rintro f ⟨v,hv⟩
  obtain ⟨tag, htag⟩ := realize v
  refine Reduces.query f tag ⟨v.length.coeff + (tag.length + 2), v.length.degree⟩
    (fun x => by rw [hv]; exact htag x) ?_
  intro x
  rw [hv]
  have h := count_length v x
  simp only [Bound.eval] at h ⊢
  rw [Nat.add_mul]
  have le : tag.length + 2 ≤ (tag.length + 2) * (x.length + 1) ^ v.length.degree :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  omega


end Holant.Oracle
