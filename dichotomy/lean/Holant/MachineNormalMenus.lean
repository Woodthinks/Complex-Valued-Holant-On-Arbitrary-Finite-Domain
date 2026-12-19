import Holant.ChannelFlagPrimeConditions
import Holant.MachineLivePortProduct

/-! Uniform menu data give a sparse predicate for the live residue evaluator.
The good-prime proof concerns existence of normal forms. The evaluator
continues to work from the computed closed tables. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular

open Channel.Filtration Descent Many.Restart

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

omit [Fintype D] [DecidableEq D] in
theorem Sparse.of_prime_threshold {good : Instance F → ℕ → Prop} {N : ℕ}
    (h : ∀ (G : Instance F), 0 < G.vertices → ∀ p, p.Prime → N < p → good G p) :
    Sparse good := by
  refine ⟨Bound.const (N + 1), fun G hG => ⟨Finset.range (N + 1), by simp, ?_⟩⟩
  intro p hp hbad
  exact h G hG p hp (Nat.lt_of_succ_le (Nat.le_of_not_lt
    (fun hlt => hbad (Finset.mem_range.mpr hlt))))

omit [Fintype D] [DecidableEq D] in
theorem exists_format_arity_bound (F : Alphabet D) : ∃ b : ℕ, ∀ i : F.Label, F.degree i ≤ b := by
  classical
  exact ⟨Finset.univ.sup F.degree, fun i => Finset.le_sup (Finset.mem_univ i)⟩

variable [Nonempty D]

/-- A good characteristic for the live evaluator is one in which every
computed nonzero closed residue has the specified normal form. -/
def NormalizesLive (T : Integral.Model F)
    (normal : (G : Instance F) → (k : Type) → [Field k] →
      Physical.Input k D (ports G) → Prop) (G : Instance F) (p : ℕ) : Prop :=
  ∀ {k : Type} [Field k] [Finite k] [CharP k p]
    (ρ : AdjoinRoot T.poly →+* k) (t : Physical.Input k D (ports G)),
    Reduced T ρ G t → Physical.pack (Many.ends G) t ≠ 0 → Normalizes (normal G) t p

/-- The entry palette, projective period bound and extra excluded values are
fixed throughout the descent, independently of the instance. -/
structure UniformNormalMenus (F : Alphabet D)
    (normal : (G : Instance F) → (k : Type) → [Field k] →
      Physical.Input k D (ports G) → Prop) where
  arityBound : ℕ
  arity : ∀ i : F.Label, F.degree i ≤ arityBound
  palette : Finset ℂ
  periodBound : ℕ
  extra : Set ℂ
  extra_finite : extra.Finite
  menu : ∀ (G : Instance F), 0 < G.vertices → ∀ {p : ℕ}, p.Prime →
    ∀ {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
      (v : Place k), v.Rational p →
      (∀ {n : ℕ} (hn : 0 < n), n ≤ periodBound →
        MenuPrimeConditions D arityBound palette extra hn v p) →
      (∀ i, Fintype.card (ports G i) ≤ arityBound) →
      ∀ (X : Physical.Input v.A D (ports G)) (d : Data v (Many.ends G) X),
        Nonempty (Menu p (normal G k) d)

namespace UniformNormalMenus

variable {normal : (G : Instance F) → (k : Type) → [Field k] →
    Physical.Input k D (ports G) → Prop} (M : UniformNormalMenus F normal)

include M in
theorem sparse (T : Integral.Model F) (H : Many.Whole F) : Sparse (NormalizesLive T normal) := by
  obtain ⟨E, hE, N, hN, hcond⟩ :=
    exists_bounded_menu_prime_conditions D M.arityBound M.periodBound M.palette M.extra_finite
  apply Sparse.of_prime_threshold (N := N)
  intro G hG p hp hNp k _ _ _ ρ t ht hLive
  apply ht.from_avoiding_menus H hLive hG hp hE (hN.trans_lt hNp) (normal G)
  intro L _ _ _ v hv hAvoid X d
  exact M.menu G hG hp v hv (hcond L v hNp hAvoid)
    (fun i => by simpa only [Fintype.card_fin] using M.arity (G.graph.label i)) X d

include M in
theorem easy {T : Integral.Model F} (solver : LP.Solver) (H : Many.Whole F)
    (evaluate : OnLiveWhen T (NormalizesLive T normal) (fun d => ¬d.PortProduct)) : Easy F :=
  OnLive.easy solver evaluate.onLive_of_nonProduct H (M.sparse T H)

end UniformNormalMenus

end Holant.Oracle.Modular
