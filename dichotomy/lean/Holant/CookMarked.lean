import Holant.CookDirected
import Holant.GridTransfer

/-!
# A single marked gate

All occurrences of the special label are replaced by the same matrix.
The remaining part of the contraction is a linear functional on a
synchronous tensor power, with degree equal to the number of marks.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Interpolation
open scoped Classical

variable {C L D X : Type} {A : Bundle C}

def marked (T : L → Gate A D) (V : Gate A D) : Option L → Gate A D
  | none => V
  | some i => T i

namespace Net

variable (G : Net A (Option L))

def count := Fintype.card {i // G.label i = none}
def pos : Fin G.count ≃ {i // G.label i = none} := (Fintype.equivFin _).symm

def samples (x : Fin G.n → State A D) (j : Fin G.count) : State A D × State A D :=
  let i := (G.pos j).val
  (x i, G.output x i)

def other (T : L → Gate A D) (x : Fin G.n → State A D) :=
  ∏ i, Option.elim (G.label i) 1 (fun l => T l (x i) (G.output x i))

variable [Fintype C] [DecidableEq C] [Fintype D]

def test (T : L → Gate A D) :
    Module.Dual ℂ ((Fin G.count → State A D × State A D) → ℂ) where
  toFun u := ∑ x, G.other T x * u (G.samples x)
  map_add' := by
    intro g h
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm a]

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem selected (V : Gate A D) (x : Fin G.n → State A D) :
    power G.count (tab V) (G.samples x) =
      ∏ i, if G.label i = none then V (x i) (G.output x i) else 1 := by
  let f := fun i => V (x i) (G.output x i)
  change (∏ i, f (G.pos i).val) = ∏ i, if G.label i = none then f i else 1
  rw [G.pos.prod_comp (fun i => f i.val),← Finset.prod_filter]
  exact (Finset.prod_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter
    (fun j => G.label j = none) ↔ G.label i = none) f).symm

theorem test_value (T : L → Gate A D) (V : Gate A D) :
    G.test T (power G.count (tab V)) = G.value (marked T V) := by
  change (∑ x, G.other T x * power G.count (tab V) (G.samples x)) = _
  unfold value
  apply Finset.sum_congr rfl
  intro x _
  rw [G.selected,other,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases G.label i <;> simp [marked]

end Net

variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem Available.count {G : X → Net A (Option L)} (h : Available ε ok enc G) :
    Unary ε ok enc (fun x => (G x).count) := by
  let u := fun x i => if (G x).label i = none then 1 else (0 : ℕ)
  have e := h.tag.map (fun l => l = none)
  refine (Unary.sum u h.order (e.choose (.const _ 1) (.const _ 0))).cong ?_
  intro x
  simp only [u,Finset.sum_boole,Nat.cast_id,Net.count,Fintype.card_subtype]

end Holant.Cook.Directed
