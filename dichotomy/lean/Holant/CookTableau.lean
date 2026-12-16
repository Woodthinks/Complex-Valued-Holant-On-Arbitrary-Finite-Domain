import Holant.CookSimulation

/-!
# Pairwise constraints for a machine tableau

At a fixed verifier the alphabet is finite. One letter records a bounded
window of one row of the circuit. Horizontal tests force agreement of all
overlaps. Vertical tests implement a layer, so an accepting certificate
admits precisely one filling, including the unused cells.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Tableau
open Oracle

variable (v : Verifier) (x : Word)

def rows : ℕ := v.time.eval x.length + 1
def cols : ℕ := capacity v x + 1

abbrev Site := Fin (rows v x) × Fin (cols v x)
abbrev Letter := Local v.machine
abbrev Board := Site v x → Letter v

def current (a : Letter v) := a.2.2.2.2.1

def initialBank (input guess : Option Bool) : Bank (v.machine.extra+3) :=
  fun i => if i.val = 1 then cell input else if i.val = 2 then cell guess else cell none

def acceptedStart (a : Letter v) (input : Option Bool) (live : Prop) : Prop :=
  a.2.1 = oneHot v.machine.start ∧
    (live → ∃ bit, current v a = initialBank v input (some bit)) ∧
    (¬live → current v a = initialBank v input none)

/-- Comparison bits suffice to select a fixed binary relation on letters. -/
structure Test (a b : Letter v) (input : Option Bool)
    (start live finish first last sameRow top left right nextRow sameCol : Prop) : Prop where
  flag : (a.1 = true ↔ first)
  initial : start → acceptedStart v a input live
  output : finish → first → answer v.machine a = true
  boundary : last → a.2.2.2.2.2 = fun _ => cell none
  padding : last → current v a = fun _ => cell none
  shared : sameRow → a.2.1 = b.2.1
  head : sameRow → top → a.2.2.1 = current v b
  prev : sameRow → left → a.2.2.2.1 = current v b
  next : sameRow → right → a.2.2.2.2.2 = current v b
  control : nextRow → first → b.2.1 = oneHot (nextState v.machine a)
  data : nextRow → sameCol → ¬last → current v b = fun i => nextCell v.machine i a

def compatible (t p u q : ℕ) (a b : Letter v) : Prop :=
  Test v a b x[p]? (t = 0) (p < v.length.eval x.length) (t = v.time.eval x.length)
    (p = 0) (p = capacity v x) (t = u) (q = 0) (q = p-1) (q = p+1)
    (u = t+1) (p = q)

def valid (B : Board v x) : Prop := ∀ i j,
  compatible v x i.1.val i.2.val j.1.val j.2.val (B i) (B j)

def row (w : Witness v x) (t : ℕ) : Wires (v.machine.states+1) (v.machine.extra+3) :=
  (List.replicate t (layer v.machine (capacity v x))).foldl advance
    (embed v.machine (v.machine.initial x (List.ofFn w)))

def fill (w : Witness v x) : Board v x := fun i =>
  view (row v x w i.1.val) i.2.val

theorem row_init (w : Witness v x) (p : ℕ) :
    (fun i => (row v x w 0).data i p) = initialBank v x[p]? (List.ofFn w)[p]? := by
  funext i
  simp only [row,List.replicate_zero,List.foldl_nil,embed,Machine.initial,initialBank]
  split
  · rfl
  split
  · rfl
  · simp

theorem row_succ (w : Witness v x) (t : ℕ) :
    row v x w (t+1) = advance (row v x w t) (layer v.machine (capacity v x)) := by
  unfold row
  rw [List.replicate_succ',List.foldl_append]
  rfl

theorem outside (w : Witness v x) (t p : ℕ) (hp : capacity v x ≤ p) (i : v.machine.Index) :
    (row v x w t).data i p = cell none := by
  cases t with
  | zero =>
    have hx : x.length ≤ p := by unfold capacity at hp; omega
    have hw : (List.ofFn w).length ≤ p := by
      unfold capacity at hp
      rw [List.length_ofFn]
      omega
    have e := congrFun (row_init v x w p) i
    rw [List.getElem?_eq_none hx,List.getElem?_eq_none hw] at e
    simpa [initialBank] using e
  | succ t =>
    rw [row_succ]
    simp [advance,Nat.not_lt.mpr hp]

theorem row_next (w : Witness v x) (t : ℕ) :
    (row v x w (t+1)).shared =
      oneHot (nextState v.machine (view (row v x w t) 0)) := by
  rw [row_succ]
  funext i
  simp [advance,layer]

theorem row_data (w : Witness v x) (t p : ℕ) (hp : p < capacity v x) (i : v.machine.Index) :
    (row v x w (t+1)).data i p =
      nextCell v.machine i (view (row v x w t) p) := by
  rw [row_succ]
  simp [advance,layer,hp]

theorem row_last (w : Witness v x) :
    answer v.machine (view (row v x w (v.time.eval x.length)) 0) = true ↔ Accept v x w := by
  rw [← holds_iff]
  have hw : (List.ofFn w).length = v.length.eval x.length := by simp
  have h := init_correct v.machine x (List.ofFn w) (v.time.eval x.length) (capacity v x)
  rw [hw] at h
  change _ ↔ (unroll v.machine x (v.length.eval x.length) (v.time.eval x.length) (capacity v x)).eval (List.ofFn w) = true
  unfold Net.eval
  rw [h]
  simp [unroll,evaluate_table,row]

theorem fill_valid (w : Witness v x) (hw : Accept v x w) : valid v x (fill v x w) := by
  intro i j
  unfold compatible fill
  constructor
  · simp [view]
  · intro h
    rw [h]
    refine ⟨rfl,?_,?_⟩
    · intro hp
      have hl : i.2.val < (List.ofFn w).length := by simpa using hp
      refine ⟨(List.ofFn w)[i.2.val],?_⟩
      exact (row_init v x w i.2.val).trans (by rw [List.getElem?_eq_getElem hl])
    · intro hp
      have hl : (List.ofFn w).length ≤ i.2.val := by simpa using Nat.le_of_not_gt hp
      exact (row_init v x w i.2.val).trans (by rw [List.getElem?_eq_none hl])
  · intro h e
    rw [h,e]
    exact (row_last v x w).mpr hw
  · intro h
    funext m
    exact outside v x w i.1.val (i.2.val+1) (by omega) m
  · intro h
    funext m
    exact outside v x w i.1.val i.2.val h.ge m
  · intro h
    rw [h]
    rfl
  · intro h e
    rw [h,e]
    rfl
  · intro h e
    rw [h,e]
    rfl
  · intro h e
    rw [h,e]
    rfl
  · intro h e
    rw [h,e]
    exact row_next v x w i.1.val
  · intro h e hp
    rw [h,← e]
    have hc : i.2.val < capacity v x := by
      have h' : i.2.val < capacity v x + 1 := i.2.isLt
      omega
    funext m
    exact row_data v x w i.1.val i.2.val hc m

end Holant.Cook.Tableau
