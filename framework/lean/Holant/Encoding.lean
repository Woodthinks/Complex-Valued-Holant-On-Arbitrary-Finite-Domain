import Holant.Coordinates
import Holant.Oracle
import Mathlib.Data.Nat.Bitwise

/-! Ordered incidence lists and exact answer words. Each data bit consumes a
marker and one payload bit. A zero marker terminates a field. Graph identifiers
are unary, so even isolated vertices are explicit. Rational coordinates are
encoded in binary to preserve polynomial output bounds. -/

set_option autoImplicit false
namespace Holant.Encoding
open Oracle

def push : Word → Word → Word
  | [], rest => false :: rest
  | b :: w, rest => true :: b :: push w rest

theorem push_eq {x y a b : Word} : push x a = push y b ↔ x = y ∧ a = b := by
  induction x generalizing y with
  | nil => cases y <;> simp [push]
  | cons z x ih => cases y <;> simp [push, ih, and_assoc]

theorem push_length (x a : Word) : (push x a).length = 2 * x.length + 1 + a.length := by
  induction x with
  | nil => simp [push,Nat.add_comm]
  | cons z x ih => simp [push,ih]; omega

def pack : List Word → Word
  | [] => []
  | w :: ws => push w (pack ws)

theorem pack_injective : Function.Injective pack := by
  intro x
  induction x with
  | nil =>
    intro y
    cases y with
    | nil => simp
    | cons w ws => cases w <;> simp [pack,push]
  | cons a x ih =>
    intro y
    cases y with
    | nil => cases a <;> simp [pack,push]
    | cons b y =>
      intro e
      obtain ⟨rfl,h⟩ := push_eq.mp e
      rw [ih h]

def vector {n : ℕ} (f : Fin n → Word) : Word := pack (List.ofFn f)

theorem vector_injective {n : ℕ} : Function.Injective (vector (n := n)) :=
  pack_injective.comp List.ofFn_injective

def unary (n : ℕ) : Word := List.replicate n true

theorem unary_eq {m n : ℕ} : unary m = unary n ↔ m = n := by
  simp [unary, List.replicate_inj]

def label {n : ℕ} : Option (Fin n) → Word
  | none => []
  | some i => true :: unary i.val

theorem label_injective {n : ℕ} : Function.Injective (label (n := n)) := by
  rintro (_|i) (_|j) <;> simp [label, unary_eq, Fin.ext_iff]

def slot {n : ℕ} : (Fin n × Bool) ⊕ Empty → Word
  | .inl (e,b) => b :: unary e.val
  | .inr x => x.elim

theorem slot_injective {n : ℕ} : Function.Injective (slot (n := n)) := by
  rintro (⟨i,a⟩|e) (⟨j,b⟩|f) <;> try contradiction
  simp [slot, unary_eq, Fin.ext_iff, and_comm]

variable {D : Type} {F : Alphabet D}

/-- The complete vertex label list precedes the incidence list. The first
false marker at a record boundary ends the vertex part of the input. -/
def header {n : ℕ} : List (Option (Fin n)) → Word → Word
  | [], rest => false :: rest
  | l :: ls, rest => true :: push (label l) (header ls rest)

theorem header_eq {n : ℕ} {x y : List (Option (Fin n))} {r s : Word} :
    header x r = header y s ↔ x = y ∧ r = s := by
  induction x generalizing y with
  | nil => cases y <;> simp [header]
  | cons l ls ih =>
    cases y <;> simp [header, push_eq, label_injective.eq_iff, ih, and_assoc]

theorem header_length {n : ℕ} (x : List (Option (Fin n))) (w : Word) :
    w.length ≤ (header x w).length := by
  induction x with
  | nil => simp [header]
  | cons l ls ih =>
    simp only [header, List.length_cons, push_length]
    omega

def rows (F : Alphabet D) {m n : ℕ} (G : Wiring F.degree (Fin m) (Fin n) Empty) : Word :=
  vector fun v => vector fun j => slot (G.pin ⟨v,j⟩)

theorem rows_injective (F : Alphabet D) {m n : ℕ}
    (G H : Wiring F.degree (Fin m) (Fin n) Empty) (hl : G.label = H.label)
    (h : rows F G = rows F H) : G = H := by
  rcases G with ⟨l,p⟩
  rcases H with ⟨k,q⟩
  change l = k at hl
  subst k
  have e := vector_injective h
  have epq : p = q := by
    apply Equiv.ext
    rintro ⟨v,j⟩
    exact slot_injective (congrFun (vector_injective (congrFun e v)) j)
  subst q
  rfl

def input (G : Instance F) : Word :=
  header (List.ofFn G.graph.label)
    (push (unary G.vertices) (push (unary G.edges) (rows F G.graph)))

theorem input_injective (F : Alphabet D) : Function.Injective (input (F := F)) := by
  rintro ⟨m,n,G⟩ ⟨a,b,H⟩ h
  obtain ⟨hl,ht⟩ := header_eq.mp h
  obtain ⟨hm,h'⟩ := push_eq.mp ht
  obtain ⟨hn,hg⟩ := push_eq.mp h'
  have ev : m = a := unary_eq.mp hm
  have ee : n = b := unary_eq.mp hn
  subst a b
  have eq : G = H := rows_injective F G H (List.ofFn_injective hl) hg
  subst H
  rfl

theorem size_le (G : Instance F) : G.size ≤ (input G).length := by
  apply le_trans _ (header_length _ _)
  simp only [Diagram.size, push_length, unary, List.length_replicate]
  omega

theorem bits_injective : Function.Injective Nat.bits := by
  intro x y h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

def integer : ℤ → Word
  | .ofNat n => false :: n.bits
  | .negSucc n => true :: n.bits

theorem integer_injective : Function.Injective integer := by
  rintro (x|x) (y|y) <;> simp [integer,bits_injective.eq_iff]

def rational (q : ℚ) : Word := push (integer q.num) q.den.bits

theorem rational_injective : Function.Injective rational := by
  intro x y h
  obtain ⟨hn,hd⟩ := push_eq.mp h
  exact Rat.ext (integer_injective hn) (bits_injective hd)

def answer {n : ℕ} (x : Fin n → ℚ) : Word := vector fun i => rational (x i)

theorem answer_injective {n : ℕ} : Function.Injective (answer (n := n)) := by
  intro x y h
  exact funext fun i => rational_injective (congrFun (vector_injective h) i)

variable [Fintype D] [DecidableEq D]

noncomputable def target (G : Instance F) : Word := answer (Coordinates.output G)

theorem target_eq_iff (G H : Instance F) : target G = target H ↔ partition G = partition H :=
  answer_injective.eq_iff.trans (Coordinates.output_eq_iff G H)

theorem valid (F : Alphabet D) : ∃ A, Matches input (target (F := F)) A :=
  has_completion_iff.mpr (fun _ _ h => congrArg _ (input_injective F h))

end Holant.Encoding
