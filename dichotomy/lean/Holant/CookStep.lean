import Holant.CookCircuit

/-!
# A verifier step as a layer of Boolean gates

The control state is one-hot. The head of stack i is stored in cell
zero of bank i. Pushes shift occupied positions upwards, pops downwards.
A halted state is stationary so padding with extra layers is exact.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Cook
open Oracle

variable {n : ℕ}

def oneHot (q : Fin n) (j : Fin n) : Bool := decide (j = q)

theorem oneHot_injective : Function.Injective (oneHot (n := n)) := by
  intro q r eq
  have h := congrFun eq q
  simpa [oneHot] using h.symm

def decode (defaultQ : Fin n) (x : Fin n → Bool) : Fin n :=
  if h : ∃ q, oneHot q = x then Classical.choose h else defaultQ

@[simp] theorem decode_oneHot (p q : Fin n) : decode p (oneHot q) = q := by
  have h : ∃ r, oneHot r = oneHot q := ⟨q,rfl⟩
  rw [decode,dite_eq_left h]
  exact oneHot_injective (Classical.choose_spec h)

variable (M : Machine false)

abbrev Local := Window (M.states+1) (M.extra+3)
abbrev Control := Fin (M.states+1)

def embed (s : M.State) : Wires (M.states+1) (M.extra+3) where
  shared := oneHot s.1
  data i p := cell (s.2 i)[p]?

def state (w : Local M) : Control M := decode M.start w.2.1

def tops (w : Local M) : Bank (M.extra+3) := w.2.2.1

def select (u : Option Bool) (e a b : Control M) : Control M :=
  match u with
  | none => e
  | some false => a
  | some true => b

/-- One operational step with halting made absorbing. -/
def tick (s : M.State) : M.State :=
  match M.code s.1 with
  | .halt _ => s
  | .push i b l => (l,M.update s.2 i (b :: s.2 i))
  | .pop i l => (l,M.update s.2 i (s.2 i).tail)
  | .test i e a b => (select M (s.2 i).head? e a b,s.2)
  | .query permit _ _ => Bool.noConfusion permit

def nextState (w : Local M) : Control M :=
  match M.code (state M w) with
  | .halt _ => state M w
  | .push _ _ l => l
  | .pop _ l => l
  | .test i e a b => select M (read (tops M w i)) e a b
  | .query permit _ _ => Bool.noConfusion permit

def nextCell (i : M.Index) (w : Local M) : Cell :=
  let cur := w.2.2.2.2.1 i
  match M.code (state M w) with
  | .push j b _ => if i = j then
      if w.1 then cell (some b) else w.2.2.2.1 i
    else cur
  | .pop j _ => if i = j then w.2.2.2.2.2 i else cur
  | .halt _ | .test _ _ _ _ => cur
  | .query permit _ _ => Bool.noConfusion permit

def answer (w : Local M) : Bool :=
  match M.code (state M w) with
  | .halt j => (tops M w j).2
  | _ => false

/-- Every output formula is a truth table on the specified neighboring wires. -/
def layer (k : ℕ) : Layer (M.states+1) (M.extra+3) k where
  shared j := table fun w => oneHot (nextState M w) j
  data i _ := (table fun w => (nextCell M i w).1, table fun w => (nextCell M i w).2)

theorem state_view (s : M.State) (p : ℕ) : state M (view (embed M s) p) = s.1 :=
  decode_oneHot _ _

theorem next_state (s : M.State) (p : ℕ) :
    nextState M (view (embed M s) p) = (tick M s).1 := by
  unfold nextState tick
  rw [state_view]
  cases hc : M.code s.1 with
  | test i e a b =>
    change select M (read (cell (s.2 i)[0]?)) e a b = select M (s.2 i).head? e a b
    rw [read_cell,List.head?_eq_getElem?]
  | query h => cases h
  | _ => rfl

theorem next_cell (s : M.State) (i : M.Index) (p : ℕ) :
    nextCell M i (view (embed M s) p) = cell ((tick M s).2 i)[p]? := by
  unfold nextCell tick
  rw [state_view]
  cases hc : M.code s.1 with
  | halt | test => rfl
  | push j b l =>
    by_cases h : i = j
    · subst j
      cases p <;> simp [Machine.update,view,embed]
    · simp [Machine.update,h,view,embed]
  | pop j l =>
    by_cases h : i = j
    · subst j
      simp [Machine.update,view,embed,List.getElem?_tail]
    · simp [Machine.update,h,view,embed]
  | query h => cases h

theorem layer_correct (s : M.State) {k : ℕ} (bound : ∀ i, ((tick M s).2 i).length ≤ k) :
    advance (embed M s) (layer M k) = embed M (tick M s) := by
  unfold advance
  simp only [layer,evaluate_table,next_state,next_cell,Prod.mk.eta]
  congr 1
  funext i p
  split
  · rfl
  · rw [List.getElem?_eq_none (by have := bound i; omega)]

theorem tick_step {s t : M.State} {c : ℕ}
    (h : M.step blank s = .inr (c,t)) : c = 1 ∧ tick M s = t := by
  cases hc : M.code s.1 <;>
    simp only [Machine.step,hc,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq] at h
  case push => exact ⟨h.1.symm,by rw [tick,hc]; exact h.2⟩
  case pop => exact ⟨h.1.symm,by rw [tick,hc]; exact h.2⟩
  case test i e a b =>
    refine ⟨h.1.symm,?_⟩
    simp only [tick,hc,← h.2]
    rcases s.2 i with _ | ⟨_|_,_⟩ <;> rfl
  case query un _ _ => cases un

theorem tick_halt {s : M.State} {b : Bool} (h : M.step blank s = .inl [b]) :
    tick M s = s ∧ answer M (view (embed M s) 0) = b := by
  cases hc : M.code s.1 <;> simp only [Machine.step,hc,Sum.inl.injEq,reduceCtorEq] at h
  case halt i =>
    refine ⟨by rw [tick,hc],?_⟩
    unfold answer
    rw [state_view,hc]
    change (cell (s.2 i)[0]?).2 = b
    rw [h]
    rfl

end Holant.Cook

