import Framework.PowerAlphabet
import Framework.Glue

/-! Counting a disjoint union before and after numbering its vertices. The global phase and scale are tracked by the actual closed partition values. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Powers
open Glue

variable {I V W D : Type} [DecidableEq I] [Fintype V] [Fintype W]

theorem counts (l : V → I) (i : I) :
    count l i=∑ v, if l v=i then 1 else 0 := by simp [count,Fintype.card_subtype]

theorem renamed (l : V → I) (e : W ≃ V) (i : I) : count (l ∘ e) i=count l i := by
  rw [counts,counts]
  exact e.sum_comp (fun v => if l v=i then (1 : ℕ) else 0)

theorem combined (l : V → I) (q : W → I) (i : I) :
    count (Sum.elim l q) i=count l i+count q i := by
  rw [counts,counts,counts,Fintype.sum_sum_type]
  rfl

variable {F : Alphabet D}

def unite (G H : Instance F) : Instance F :=
  rename (join (rename G (Equiv.emptySum Empty Empty).symm)
    (rename H (Equiv.emptySum Empty Empty).symm)) (Equiv.emptySum Empty Empty)

theorem unite_size (G H : Instance F) :
    (unite G H).vertices=G.vertices+H.vertices ∧ (unite G H).edges=G.edges+H.edges := by
  simp [unite,rename,join,Diagram.ofWiring]

theorem unite_count (G H : Instance F) (i : F.Label) :
    count (unite G H).graph.label i=count G.graph.label i+count H.graph.label i := by
  let e := (Fintype.equivFin (Fin G.vertices ⊕ Fin H.vertices)).symm
  exact (renamed (Sum.elim G.graph.label H.graph.label) e i).trans (combined _ _ _)

theorem unite_value [Fintype D] [DecidableEq D] (G H : Instance F) :
    Holant.partition (unite G H)=Holant.partition G * Holant.partition H := by
  unfold Holant.partition
  rw [unite,eval_rename,eval_join,Fintype.sum_unique,eval_rename,eval_rename]
  exact congrArg₂ (· * ·) (congrArg G.eval (Subsingleton.elim _ _))
    (congrArg H.eval (Subsingleton.elim _ _))

def maxWeight (F : Alphabet D) (m : Fin F.count → ℕ) :=
  Finset.univ.sup (mult F m)

theorem expand_size (F : Alphabet D) (m : Fin F.count → ℕ) {B : Type}
    (G : Diagram (alphabet F m) B) :
    (expand F m G).vertices ≤ G.vertices * maxWeight F m ∧ (expand F m G).edges=G.edges := by
  constructor
  · change Fintype.card (Copies (mult F m) (unpack F m G).label) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin G.vertices, maxWeight F m := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_fin]; exact Finset.le_sup (f := mult F m) (Finset.mem_univ _)
      _ = _ := by simp
  exact Fintype.card_fin _

end Holant.Framework.Powers
