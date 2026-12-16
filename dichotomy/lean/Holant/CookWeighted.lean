import Holant.CookStrict

/-!
# Spin multiplicities

A closed circuit carrying projector i contributes its rank m(i).
The anchors and the selected size determine how many times each rank
occurs. Consequently all independent sets of the prescribed size have
the same positive total multiplicity after summing over compatible pairs.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open Oracle
open scoped Classical

variable {I X : Type} [Fintype I] {W : Matrix I I ℝ} {a b : I}
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {P : Presentation ℂ}

def MultiGraph.weighted (G : MultiGraph) (W : Matrix I I ℝ) (m : I → ℕ) :=
  ∑ σ : Fin G.n → I, ((∏ i, m (σ i) : ℕ) : ℂ) *
    (energy W σ (fun e => G.edge e.1 e.2) : ℂ)

def MultiGraph.WeightedSolver (ε : Bool) (ok : Answer → Prop) (P : Presentation ℂ)
    (W : Matrix I I ℝ) (m : I → ℕ) : Prop :=
  ∀ {X : Type} {enc : X → Word} (G : X → MultiGraph), Available ε ok enc G →
    Exact ε ok enc P.basis P.map (fun x => (G x).weighted W m)

namespace PairModel

variable (t : Task) (m : I → ℕ)

def fee (s : State t I) : ℕ := ∏ v, m (spins t s v)
def amount (i j : I) := m i^(t.n-t.m+1) * m j^(t.m+1)
def allowance (W : Matrix I I ℝ) (a b : I) :=
  ∑ p : {x // compatible W a b x}, amount t m p.val.1 p.val.2

omit [Fintype I] in
theorem fee_lift (i j : I) (σ : Fin t.n → Bool) (hs : weight σ = t.m) :
    fee t m (i,j,lift i j σ) = amount t m i j := by
  have eq : (∏ k, m (lift i j σ k)) = m i^(t.n-t.m) * m j^t.m := by
    have e := product_lift t i j (fun x => (m x : ℝ)) σ hs
    unfold target at e
    exact_mod_cast e
  simp only [fee,Vertex,spins,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,eq,amount,pow_succ]
  ac_rfl

theorem allowance_pos (hm : ∀ i, 0 < m i) (W : Matrix I I ℝ) (a b : I) :
    0 < allowance t m W a b := by
  let p : {x // compatible W a b x} := ⟨(a,b),rfl,rfl,rfl⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun i : {x // compatible W a b x} => amount t m i.val.1 i.val.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
  exact Nat.mul_pos (pow_pos (hm _) _) (pow_pos (hm _) _)

theorem weighted_count (pair : Best W a b) :
    (∑ s : State t I, if accepted t W a b s then fee t m s else 0) =
      allowance t m W a b * t.eval := by
  have size : Fintype.card {σ // independent t.bad t.m σ} = t.eval := by
    unfold Task.eval sets models
    exact congrArg (@Fintype.card {σ // independent t.bad t.m σ}) (Subsingleton.elim _ _)
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp :
    ∀ s, s ∈ Finset.univ.filter (accepted t W a b) ↔ accepted t W a b s)]
  rw [← (correspondence t pair).sum_comp, Fintype.sum_prod_type]
  unfold allowance
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ _ : {σ // independent t.bad t.m σ}, amount t m p.val.1 p.val.2 := by
      exact Finset.sum_congr rfl (fun σ _ => fee_lift t m _ _ _ σ.property.1)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,size,smul_eq_mul,mul_comm]

theorem weighted_moments (W : Matrix I I ℝ) (k : Sensor → ℕ) :
    (graph t k).weighted W m =
      ∑ s : State t I, (fee t m s : ℂ) * ∏ c, (observe t W s c : ℂ)^k c := by
  change (∑ σ : Vertex t → I, ((∏ i, m (σ i) : ℕ) : ℂ) *
    (energy W σ (∑ c, k c • links t c) : ℂ)) = _
  rw [← (spins t).sum_comp (fun σ => ((∏ i, m (σ i) : ℕ) : ℂ) *
    (energy W σ (∑ c, k c • links t c) : ℂ))]
  simp only [energy_sum,energy_multiple,cost,Complex.ofReal_prod,Complex.ofReal_pow,fee]

variable {t : X → Task}

theorem allowance_program (h : Explicit ε ok enc t) (W : Matrix I I ℝ) (a b : I) :
    Binary ε ok enc (fun x => allowance (t x) m W a b) :=
  Binary.sum_fixed (f := fun x (p : {s // compatible W a b s}) =>
    amount (t x) m p.val.1 p.val.2) (fun p =>
      ((Binary.const enc (m p.val.1)).pow
        ((h.vertices.sub h.request).add (.const _ 1))).mul
      ((Binary.const enc (m p.val.2)).pow (h.request.add (.const _ 1))))

theorem weighted_solve (hm : ∀ i, 0 < m i) (hw : ∀ i j, Fractional P.map (W i j : ℂ))
    (oracle : MultiGraph.WeightedSolver ε ok P W m) (h : Explicit ε ok enc t)
    (pair : Best W a b) : Binary ε ok enc (fun x => (t x).eval) := by
  have n := h.vertices
  have cap := (((n.mul n).mul (.const _ 2)).add n).add (.const _ 1)
  have p := Exact.weighted_filters P.injective (letters W) (fun i => hw i.1 i.2)
    (fun x => budget (t x)) cap (J := fun x => State (t x) I)
    (fun x s => (fee (t x) m s : ℂ)) (fun x s c => (observe (t x) W s c : ℂ))
    (fun x c => (request (t x) W a b c : ℂ))
    (requested hw h a b) (fun x => attainable (t x) W) (by
      intro Y code d k hd hk
      apply (oracle _ (available (h.read d hd) k hk)).cong
      exact fun _ => weighted_moments _ _ _ _)
  have size : Binary ε ok enc (fun x => allowance (t x) m W a b * (t x).eval) := by
    refine Exact.extract (k := fun x => allowance (t x) m W a b * (t x).eval)
      (p.cong ?_) P.injective
    intro x
    rw [← weighted_count _ _ pair, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases e : accepted (t x) W a b s
    · rw [ite_eq_left e,ite_eq_left (by simpa only [Complex.ofReal_inj] using
        (show ∀ c, observe (t x) W s c = request (t x) W a b c from e))]
    · rw [ite_eq_right e,ite_eq_right (by
        intro h'
        exact e (fun c => Complex.ofReal_inj.mp (h' c))),Nat.cast_zero]
  apply (size.div (allowance_program m h W a b)).cong
  intro x
  exact Nat.mul_div_cancel_left _ (allowance_pos _ _ hm _ _ _)

end PairModel

theorem MultiGraph.hard_of_weighted {S : Type} {e answer : S → Word}
    (legal : ∃ A, Matches e answer A) (strict : Channel.StrictClassical W)
    (hw : ∀ i j, Fractional P.map (W i j : ℂ)) {m : I → ℕ} (hm : ∀ i, 0 < m i)
    (oracle : WeightedSolver true (Matches e answer) P W m) : Hard e answer := by
  obtain ⟨a,b,pair⟩ := PairModel.best_exists strict
  exact Task.hard_of_program legal
    (fun v => PairModel.weighted_solve m hm hw oracle (Tableau.explicit v) pair)

end Holant.Cook
