import Framework.Multiplicity
import Framework.TwinLanguage

/-! Tensor powers as vertex labels on the original state set. The free equality vertex is kept with multiplicity one. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Powers


variable {D B : Type} (F : Alphabet D) (m : Fin F.count → ℕ)

def mult : F.Label → ℕ
  | none => 1
  | some i => m i

def alphabet : Alphabet D where
  count := F.count
  arity := arities m F.arity
  entry := weight m F.entry
  algebraic i x := (IsIntegral.prod _ (fun k _ =>
    (F.algebraic i (fun j => x (finProdFinEquiv (k,j)))).isIntegral)).isAlgebraic

theorem degree : arities (mult F m) F.degree=(alphabet F m).degree := by
  funext i;cases i <;> rfl

variable [DecidableEq D]

theorem weights :
    (alphabet F m).table=Twin.relabel (degree F m) (weight (mult F m) F.table) := by
  funext i x
  cases i
  · change Fin 2 → D at x
    change _=∏ j : Fin 1, (if x (finProdFinEquiv (j,(0 : Fin 2)))=
      x (finProdFinEquiv (j,(1 : Fin 2))) then (1:ℂ) else 0)
    rw [Fin.prod_univ_one];rfl
  rfl

variable [Fintype D]

theorem compress (G : Diagram F B) (k : ∀ i, mult F m i ∣ count G.graph.label i) :
    ∃ H : Diagram (alphabet F m) B, H.vertices ≤ G.vertices ∧ H.edges=G.edges ∧ H.eval=G.eval := by
  obtain ⟨H,_,e⟩ := regroup (D := D) (mult F m) G.graph k
  refine ⟨Diagram.ofWiring (Twin.regrade (degree F m) H),?_,Fintype.card_fin _,?_⟩
  · exact (order_bound (mult F m) G.graph.label).trans (Fintype.card_fin _).le
  funext x
  erw [Diagram.eval_ofWiring,weights]
  exact (congrFun (Twin.regrade_eval (degree F m) H _) x).trans (e F.table x)

def unpack (G : Diagram (alphabet F m) B) :=
  (Twin.regrade (degree F m)).symm G.graph

def expand (G : Diagram (alphabet F m) B) : Diagram F B :=
  Diagram.ofWiring (split (mult F m) (unpack F m G))

theorem expand_eval (G : Diagram (alphabet F m) B) :
    (expand F m G).eval=G.eval := by
  funext x
  rw [expand,Diagram.eval_ofWiring,split_eval]
  have e := congrFun (Twin.regrade_eval (degree F m) (unpack F m G)
    (weight (mult F m) F.table)) x
  erw [unpack,Equiv.apply_symm_apply] at e
  unfold Diagram.eval
  rw [weights]
  exact e.symm

end Holant.Framework.Powers
