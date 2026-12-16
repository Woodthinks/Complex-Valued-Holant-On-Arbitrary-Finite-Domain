import Holant.CookPalette

/-!
# Cost of a forbidden pair

For an allowed ordered pair use two edges to the first anchor. For a
forbidden ordered pair replace them by the original edge and a loop at
the anchor. This preserves the weight of three Boolean configurations,
and strictly increases the weight of the doubly selected configuration.
No regularity assumption on the original graph is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.PairModel
open scoped Classical

variable {I : Type} {W : Matrix I I ℝ} {a b : I} (t : Task)

abbrev Arc := Fin t.n × Fin t.n

def reference (W : Matrix I I ℝ) (a : I) (f : Fin t.n → I) (e : Arc t) :=
  W (f e.1) a * W (f e.2) a

def replaced (W : Matrix I I ℝ) (a : I) (f : Fin t.n → I) (e : Arc t) :=
  if t.bad e.1 e.2 then W (f e.1) (f e.2) * W a a else reference t W a f e

theorem ref_total {f : Fin t.n → I} (h : Locked t W a b f) :
    (∏ e, reference t W a f e) = (target t (W a a) (W a b))^(2*t.n) := by
  rw [Fintype.prod_prod_type,Nat.two_mul,pow_add]
  simp [reference,Finset.prod_mul_distrib,Finset.prod_pow,h.left]

namespace Best
variable (h : Best W a b)
include h

theorem ref_pos (σ : Fin t.n → Bool) (e : Arc t) :
    0 < reference t W a (lift a b σ) e := by
  have g (i) : 0 < W (lift a b σ i) a := by
    unfold lift
    split
    · rw [h.symmetric b a]
      exact h.edge
    · exact h.diag _
  exact mul_pos (g _) (g _)

theorem comparison (σ : Fin t.n → Bool) (e : Arc t) :
    reference t W a (lift a b σ) e ≤ replaced t W a (lift a b σ) e ∧
    (reference t W a (lift a b σ) e = replaced t W a (lift a b σ) e ↔
      σ e.1 = true → σ e.2 = true → ¬t.bad e.1 e.2) := by
  by_cases ht : t.bad e.1 e.2
  · have gt : W b a * W b a < W b b * W a a := by
      rw [← sq]
      exact h.valid.2.2.2.1 b a (Ne.symm h.dist)
    cases hi : σ e.1 <;> cases hj : σ e.2 <;>
      simp [replaced,reference,ht,lift,hi,hj,h.symmetric a b,mul_comm (W a a),gt.le,gt.ne]
  · simp [replaced,ht]

theorem equality_test (σ : Fin t.n → Bool) (hs : weight σ = t.m) :
    (∏ e, replaced t W a (lift a b σ) e) = (target t (W a a) (W a b))^(2*t.n) ↔
    independent t.bad t.m σ := by
  rw [← ref_total t (h.lock t σ hs)]
  constructor
  · intro e
    have ref := h.ref_pos t σ
    have le (i) := (h.comparison t σ i).1
    have gt (i) := (ref i).trans_le (le i)
    have q := attainment (fun i => (ref i).le) gt le e.symm
    exact ⟨hs,fun i j => (h.comparison t σ (i,j)).2.mp (q (i,j))⟩
  · intro g
    exact Finset.prod_congr rfl (fun i _ =>
      ((h.comparison t σ i).2.mpr (g.2 _ _)).symm)

end Best

def checks (W : Matrix I I ℝ) (a b : I) (f : Fin t.n → I) :=
  Locked t W a b f ∧
  (∏ e, replaced t W a f e) = (target t (W a a) (W a b))^(2*t.n)

theorem checks_iff (h : Best W a b) (f : Fin t.n → I) :
    checks t W a b f ↔ ∃ σ, independent t.bad t.m σ ∧ lift a b σ = f := by
  constructor
  · rintro ⟨hl,he⟩
    obtain ⟨σ,rfl,hs⟩ := h.force t hl
    exact ⟨σ,(h.equality_test t σ hs).mp he,rfl⟩
  · rintro ⟨σ,hs,rfl⟩
    exact ⟨h.lock t σ hs.1,(h.equality_test t σ hs.1).mpr hs⟩

theorem lift_injective (a b : I) (h : a ≠ b) {n : ℕ} :
    Function.Injective (lift (n := n) a b) := by
  intro σ τ e
  funext i
  have q := congrFun e i
  cases h₁ : σ i <;> cases h₂ : τ i <;> simp_all [lift,Ne.symm h]

end Holant.Cook.PairModel
