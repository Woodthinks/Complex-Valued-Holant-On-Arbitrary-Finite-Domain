import Holant.ManyValues
import Holant.Coordinates

/-! Packing a whole instance as one operator. A cover of the packed
operator is an actual instance over the very same alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix

variable {D : Type} {F : Alphabet D} (G : Instance F)

abbrev Color := Fin G.edges

def ends := G.graph.pin.trans (Equiv.sumEmpty _ _)

def opened : Wiring F.degree (Fin G.vertices) Empty (Color G × Bool) where
  label := G.graph.label
  pin := (ends G).trans (Equiv.emptySum (Empty × Bool) _).symm

def number (n : ℕ) : Fin n × (Empty ⊕ Color G) ≃ Fin (n * G.edges) :=
  ((Equiv.refl _).prodCongr (Equiv.emptySum _ _)).trans finProdFinEquiv

def expand (b : Sheets (Color G)) : Instance F where
  vertices := b.n * G.vertices
  edges := b.n * G.edges
  graph := ((opened G).expand b.wire).rename finProdFinEquiv.symm (number G b.n)

theorem size_expand (b : Sheets (Color G)) : (expand G b).size = b.n * G.size :=
  (Nat.mul_add _ _ _).symm

variable [Fintype D] [DecidableEq D]

def network : Op (Color G) D := Matrix.of fun x y =>
  (opened G).eval F.table fun p => if p.2 then y p.1 else x p.1

theorem partition_expand (b : Sheets (Color G)) :
    partition (expand G b) = b.value (network G) := by
  rw [partition,Diagram.eval,expand,Wiring.eval_rename,Wiring.eval_expand,value_formula]
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  change (opened G).eval F.table _ = (opened G).eval F.table _
  apply congrArg
  funext p
  rcases p with ⟨a,_|_⟩ <;> rfl

theorem algebraic_cover (b : Sheets (Color G)) : IsAlgebraic ℚ (b.value (network G)) := by
  rw [← partition_expand]
  exact Coordinates.partition_algebraic _

theorem network_entry (x y : Color G → D) :
    network G x y = ∏ v, F.table (G.graph.label v) fun i =>
      let p := ends G ⟨v,i⟩
      if p.2 then y p.1 else x p.1 := by
  rw [network,Matrix.of_apply,Wiring.eval,Fintype.sum_unique]
  rfl

theorem trace_network : trace (network G) = partition G := by
  rw [Matrix.trace,partition,Diagram.eval,Wiring.eval]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply,network_entry]
  refine Finset.prod_congr rfl fun v _ => congrArg _ ?_
  funext i
  have h (t : (Fin G.edges × Bool) ⊕ Empty) :
      (if ((Equiv.sumEmpty _ _) t).2 then x ((Equiv.sumEmpty _ _) t).1
       else x ((Equiv.sumEmpty _ _) t).1) =
         Sum.elim (fun p : Fin G.edges × Bool => x p.1) Empty.elim t := by
    rcases t with ⟨_,_|_⟩|e
    · rfl
    · rfl
    · exact e.elim
  exact h _

def trivial (C : Type) : Sheets C := ⟨1,fun _ => 1⟩

omit [DecidableEq D] in
theorem value_trivial {C : Type} [Fintype C] [DecidableEq C] (T : Op C D) :
    (trivial C).value T = trace T := by
  let e : (Fin 1 → C → D) ≃ (C → D) :=
    { toFun := fun x => x 0
      invFun := fun x _ => x
      left_inv := by intro x; funext i; exact congrArg x (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  rw [value_formula,Matrix.trace]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change (∏ i : Fin 1, T (x i) (x i)) = _
  rw [Fintype.prod_unique]
  rfl

end Holant.Many
