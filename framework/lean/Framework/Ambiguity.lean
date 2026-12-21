import Framework.WeylTest

/-! The input to the recognition test as a finite sum over the original
states. Its normalization uses q^(-k) for our unnormalized Weyl columns.
Changing the normalization by a nonzero scalar preserves every charge. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Weyl
open Matrix Charge Structure Spaces
open scoped ComplexConjugate
variable {D A : Type} [Field D] [Fintype D] [DecidableEq D] {ψ : AddChar D ℂ}
variable [Fintype A] [DecidableEq A] (h : ψ.IsPrimitive)

def ambiguity (ψ : AddChar D ℂ) (f : Table D A) (v : A → D × D) :=
  ∑ x : A → D, f (fun a => x a+(v a).1) * conj (f x) * ψ (-∑ a, (v a).2*x a)

omit [DecidableEq D] [Fintype D] [Fintype A] in
theorem character_sum (ψ : AddChar D ℂ) (f : A → D) (s : Finset A) :
    (∏ i ∈ s, ψ (-f i))=ψ (-∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ψ.map_zero_eq_one]
  | insert i s n t =>
    rw [Finset.sum_insert n,Finset.prod_insert n,neg_add,ψ.map_add_eq_mul,t]

theorem coordinate (f : Table D A) (v : A → D × D) :
    (systemLetters h).read v (fun z => f (fun a => (z a).1)*conj (f (fun a => (z a).2))) =
      (Fintype.card D : ℂ)⁻¹ ^ Fintype.card A * ambiguity ψ f v := by
  let t := fun (x : A → D) (a : A) => (x a+(v a).1,x a)
  rw [Letters.read_apply,dual,ambiguity,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective t
    (fun _ _ e => funext fun i => congrArg Prod.snd (congrFun e i)) _ _
  · intro z m
    obtain ⟨i,b⟩ : ∃ i, (z i).1 ≠ (z i).2 + (v i).1 := by
      by_contra! k
      exact m ⟨fun i => (z i).2,funext fun i => Prod.ext (k i).symm rfl⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ?_,zero_mul]
    simp [CapBasis.analysis,system,W,b]
  intro x
  have e : ∏ i, (system h).analysis (v i) (t x i) =
      ((Fintype.card D : ℂ)⁻¹ ^ Fintype.card A) * ψ (-∑ a, (v a).2*x a) := by
    simp only [CapBasis.analysis,system,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,t,W,
      ↓reduceIte,neg_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    rw [character_sum]
  rw [e]
  unfold t
  ring

def computed (ψ : AddChar D ℂ) (F : Alphabet D) :=
  AddSubmonoid.closure {c | ∃ (i : Fin F.count) (v : Fin (F.arity i) → D × D),
    ambiguity ψ (F.entry i) v ≠ 0 ∧ total mate v=c}

theorem computed_eq (F : Alphabet D) : computed ψ F = allowed h F := by
  unfold computed allowed Letters.charges
  apply congrArg AddSubmonoid.closure
  ext c
  change (∃ i v, ambiguity ψ (F.entry i) v ≠ 0 ∧ total mate v=c) ↔
    ∃ i v, (systemLetters h).read v (fun z => F.entry i (fun a => (z a).1) *
      conj (F.entry i (fun a => (z a).2))) ≠ 0 ∧ total mate v=c
  have k : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [coordinate h,mul_ne_zero_iff,ne_eq,pow_ne_zero _ (inv_ne_zero k),
    not_false_eq_true,true_and]

theorem exact_test (F : Alphabet D) (p : (system h).Supplied (bend (F := F))) :
    (∀ M ∈ ordinary F, ∃ (i : D × D) (c : ℂ), M=c • W ψ i.1 i.2) ↔
      ∀ s t : D × D, s ≠ t → letter mate s - letter mate t ∉ computed ψ F := by
  rw [computed_eq h,recognition h F p]

end Holant.Framework.Weyl
