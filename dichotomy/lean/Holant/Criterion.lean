import Holant.Gauge
import Holant.Marginal
import Mathlib.Tactic.FinCases

/-! The bouquet version of the directed ordinary test. A vertex and its
adjoint have opposite variance at all positions. A contraction joins two
occurrences of opposite variance of the same loop type. Boundary bundles may
be empty. A basis index in one bundle can enumerate its tuples in any order. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Directed

def order : Fin 4 ≃ Port where
  toFun := ![(false,false), (false,true), (true,false), (true,true)]
  invFun p := Cover.args 0 1 2 3 p
  left_inv := by decide
  right_inv := by decide

inductive Site where
  | tensor (adjoint : Bool)
  | wire (kind : Bool)

def arity : Site → ℕ
  | .tensor _ => 4
  | .wire _ => 2

def opposite (p : Port) : Port := (p.1, !p.2)

def color : (k : Site) → Fin (arity k) → Port
  | .tensor b, j => if b then opposite (order j) else order j
  | .wire a, j => (a, decide (j.val = 1))

variable {D : Type} [DecidableEq D]

def weight (T : Four D) : (k : Site) → (Fin (arity k) → D) → ℂ
  | .tensor b, x => if b then star (T (x ∘ order.symm)) else T (x ∘ order.symm)
  | .wire _, x => if x (0 : Fin 2) = x (1 : Fin 2) then 1 else 0

abbrev Ends (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c

structure Test (a b c : ℕ) where
  vertices : ℕ
  edges : ℕ
  graph : Wiring arity (Fin vertices) (Fin edges) (Ends a b c)
  typed : ∀ i, let p := graph.pin.symm (.inl (i,false))
               let q := graph.pin.symm (.inl (i,true))
               color (graph.label p.1) p.2 = opposite (color (graph.label q.1) q.2)

variable [Fintype D]

def output {a b c : ℕ} {X Y Z : Type} (g : Test a b c) (T : Four D)
    (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D)) :
    Marginal.Tensor X Y Z :=
  fun x y z => g.graph.eval (weight T) (Sum.elim (u x) (Sum.elim (v y) (w z)))

def Ordinary (T : Four D) : Prop :=
  ∀ (a b c : ℕ) (g : Test a b c) (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D)),
    Marginal.Pass (output g T u v w)

def bundle : Port ≃ Ends 1 1 2 where
  toFun := Cover.args (.inl 0) (.inr (.inl 0)) (.inr (.inr 0)) (.inr (.inr 1))
  invFun
    | .inl _ => (false,false)
    | .inr (.inl _) => (false,true)
    | .inr (.inr i) => (true, decide (i.val = 1))
  left_inv := by decide
  right_inv := by decide

def singletonPin : (Σ _ : Fin 1, Fin 4) ≃ Fin 4 where
  toFun p := p.2
  invFun j := ⟨0, j⟩
  left_inv := by rintro ⟨i,j⟩; fin_cases i; rfl
  right_inv _ := rfl

def single : Test 1 1 2 where
  vertices := 1
  edges := 0
  graph := {
    label := fun _ => .tensor false
    pin := singletonPin.trans (order.trans (bundle.trans (Equiv.emptySum _ _).symm)) }
  typed i := Fin.elim0 i

def one : D ≃ (Fin 1 → D) where
  toFun d _ := d
  invFun x := x 0
  left_inv _ := rfl
  right_inv := by intro x; funext j; fin_cases j; rfl

def two : (D × D) ≃ (Fin 2 → D) where
  toFun d := ![d.1,d.2]
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv := by intro x; funext j; fin_cases j <;> rfl

theorem output_single (T : Four D) :
    output single T one one two = Marginal.split T := by
  funext x y z
  have : Unique (Fin single.vertices) := inferInstanceAs (Unique (Fin 1))
  have : Unique (Fin single.edges → D) := inferInstanceAs (Unique (Fin 0 → D))
  unfold output Wiring.eval Wiring.term
  rw [Fintype.sum_unique, Fintype.prod_unique]
  change T _ = T _
  apply congrArg T
  funext p
  rcases p with ⟨_|_, _|_⟩ <;> rfl

theorem raw_split {T : Four D} (h : Ordinary T) : Marginal.Pass (Marginal.split T) := by
  rw [← output_single]
  exact h 1 1 2 single D D (D × D) one one two

/-- List the selected loop first. -/
def loop (T : Four D) (a : Bool) (i j k l : D) : ℂ :=
  if a then T (Cover.args k l i j) else T (Cover.args i j k l)

def Balanced (T : Four D) : Prop :=
  ∀ a i j,
    (∑ k, ∑ u, ∑ v, loop T a i k u v * star (loop T a j k u v)) =
    (∑ k, ∑ u, ∑ v, loop T a k j u v * star (loop T a k i u v))

def Reflected (T : Four D) : Prop := ∀ i j k l,
  T (Cover.args i j k l) = star (T (Cover.args j i l k))

omit [DecidableEq D] in
theorem reflected_balanced {T : Four D} (h : Reflected T) : Balanced T := by
  have e (a : Bool) (i j k l : D) :
      loop T a i j k l = star (loop T a j i l k) := by
    cases a
    · exact h i j k l
    · exact h k l i j
  intro a i j
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [e a i k v u, e a j k v u, star_star, mul_comm]

def PassesBase (T : Four D) : Prop :=
  ∀ U ∈ closure (Gauge.orbit T), Balanced U → U ≠ 0 → Ordinary U

def Passes (F : Alphabet D) : Prop := ∀ G : Gadget F, PassesBase G.eval

theorem base_failure {T : Four D} (hb : Balanced T) (hn : T ≠ 0)
    (hf : ¬ Marginal.Pass (Marginal.split T)) : ¬ PassesBase T :=
  fun h => hf (raw_split (h T (Gauge.mem_closure T) hb hn))

theorem failure_iff (F : Alphabet D) :
    ¬Passes F ↔ ∃ (G : Gadget F) (U : Four D),
      U ∈ closure (Gauge.orbit G.eval) ∧ Balanced U ∧ U ≠ 0 ∧ ¬Ordinary U := by
  unfold Passes PassesBase
  push Not
  rfl

theorem cover_eval {F : Alphabet D} (G : Gadget F) {U : Four D}
    (h : U ∈ closure (Gauge.orbit G.eval)) (c : Cover) :
    partition (G.expand c) = c.value U :=
  (G.partition_expand c).trans (Gauge.closure_invariant h c).symm

theorem vanishing {F : Alphabet D} (G : Gadget F)
    (h : 0 ∈ closure (Gauge.orbit G.eval)) (c : Cover) (hc : 0 < c.n) :
    partition (G.expand c) = 0 := by
  rw [cover_eval G h]
  have : Nonempty (Fin c.n) := ⟨⟨0,hc⟩⟩
  simp [Cover.value, Nat.ne_of_gt hc]

end Holant.Directed
