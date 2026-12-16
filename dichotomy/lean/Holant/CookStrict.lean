import Holant.CookLinkProgram
import Holant.MachineFilters
import Holant.MachineOrder

/-!
# Hardness from strict principal minors

The source matrix is symmetric and nonnegative, with positive diagonal,
strict two-by-two principal contrasts, and some positive off-diagonal
entry. Any oracle program evaluating its graph partition function on
available graphs therefore computes the accepting-certificate count of
every polynomial verifier. No pinning or unary oracle is required.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open Oracle
open scoped Classical

variable {I X : Type} [Fintype I] {W : Matrix I I ℝ}
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {P : Presentation ℂ} {t : X → Task}

def MultiGraph.Solver (ε : Bool) (ok : Answer → Prop) (P : Presentation ℂ)
    (W : Matrix I I ℝ) : Prop :=
  ∀ {X : Type} {enc : X → Word} (G : X → MultiGraph), Available ε ok enc G →
    Exact ε ok enc P.basis P.map (fun x => ((G x).partition W : ℂ))

namespace PairModel

def letters (W : Matrix I I ℝ) (e : I × I) : ℂ := W e.1 e.2

omit [Fintype I] in
theorem requested (hw : ∀ i j, Fractional P.map (W i j : ℂ))
    (h : Explicit ε ok enc t) (a b : I) (c : Sensor) :
    Exact ε ok enc P.basis P.map (fun x => (request (t x) W a b c : ℂ)) := by
  have z (i j) := Exact.constant (ε := ε) (ok := ok) enc P.basis (hw i j)
  have both (i j k l : I) : Exact ε ok enc P.basis P.map
      (fun x => (target (t x) (W i j) (W k l) : ℂ)) := by
    simp only [target,Complex.ofReal_mul,Complex.ofReal_pow]
    exact ((z i j).pow (h.vertices.sub h.request)).mul ((z k l).pow h.request)
  cases c <;> simp only [request]
  · exact z a a
  · exact z b b
  · exact z a b
  · exact both a a b b
  · exact both a a a b
  · exact both a b b b
  · simp only [Complex.ofReal_pow]
    exact (both a a a b).pow ((Unary.const enc 2).mul h.vertices)

theorem attainable (t : Task) (W : Matrix I I ℝ) (s : State t I) (c : Sensor) :
    ∃ i, monomial (letters W) (budget t) i = (observe t W s c : ℂ) := by
  rw [← cost t W s c]
  unfold energy
  simp only [Complex.ofReal_prod,Complex.ofReal_pow]
  exact product_list (letters W) (fun e => (spins t s e.1,spins t s e.2)) (links t c)
    (budget t) (links_budget t c)

theorem solve (hw : ∀ i j, Fractional P.map (W i j : ℂ))
    (oracle : MultiGraph.Solver ε ok P W) (h : Explicit ε ok enc t)
    {a b : I} (pair : Best W a b) : Binary ε ok enc (fun x => (t x).eval) := by
  have n := h.vertices
  have cap := (((n.mul n).mul (.const _ 2)).add n).add (.const _ 1)
  have p := Exact.filters P.injective (letters W) (fun i => hw i.1 i.2)
    (fun x => budget (t x)) cap (J := fun x => State (t x) I)
    (fun x s c => (observe (t x) W s c : ℂ)) (fun x c => (request (t x) W a b c : ℂ))
    (requested hw h a b) (fun x => attainable (t x) W) (by
      intro Y code d k hd hk
      apply (oracle _ (available (h.read d hd) k hk)).cong
      intro y
      rw [moments]
      simp only [Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_pow])
  have size : Binary ε ok enc (fun x => models (accepted (t x) W a b)) := by
    refine Exact.extract (k := fun x => models (accepted (t x) W a b)) (p.cong ?_) P.injective
    intro x
    rw [Finset.sum_boole,models_filter]
    congr 2
    exact Finset.filter_congr (fun s _ => by simp [accepted])
  have pos := positive W a b
  apply (size.div (.const enc (multiplicity W a b))).cong
  intro x
  rw [count _ pair,Nat.mul_div_cancel_left _ pos]

end PairModel

namespace MultiGraph

theorem hard_of_strict {S : Type} {e answer : S → Word} (legal : ∃ A, Matches e answer A)
    (strict : Channel.StrictClassical W) (hw : ∀ i j, Fractional P.map (W i j : ℂ))
    (oracle : Solver true (Matches e answer) P W) :
    Hard e answer := by
  obtain ⟨a,b,pair⟩ := PairModel.best_exists strict
  exact Task.hard_of_program legal
    (fun v => PairModel.solve hw oracle (Tableau.explicit v) pair)

end MultiGraph
end Holant.Cook
