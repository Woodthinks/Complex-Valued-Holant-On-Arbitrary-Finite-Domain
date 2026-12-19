import Holant.QuadraticSpecialization
import Holant.QuadraticNorm

/-!
# The Pauli support test after reduction

Flat moduli on the complex coset make the live products of corresponding
ket and dual entries constant in the presentation ring. Normalization gives
a surviving pair at every place, so the whole coset survives there. The
reciprocal-sum identity then proves the support test on a product of local
factors, including pullbacks of those factors to a wiring.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {R G B K : Type} [CommRing R] [AddCommGroup G] [AddCommGroup B] [Field K]

namespace Phase

variable [Fintype G] (Q : Phase G ℂ)

theorem pair_unitary (x y : G) : Complex.normSq (Q.pair x y) = 1 := by
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one
    (show Fintype.card G ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← map_pow,← Q.pair_nsmul,card_nsmul_eq_zero,Q.pair_zero,Complex.normSq_one,one_pow]

theorem val_unitary (x : G) : Complex.normSq (Q.val x) = 1 := by
  have hp (n : ℕ) : Complex.normSq (Q.val (n • x)) = Complex.normSq (Q.val x) ^ n := by
    induction n with
    | zero => rw [zero_smul,Q.zero,Complex.normSq_one,pow_zero]
    | succ n ih => rw [succ_nsmul,Q.shift,map_mul,map_mul,Q.pair_unitary,mul_one,ih,pow_succ]
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one
    (show Fintype.card G ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← hp,card_nsmul_eq_zero,Q.zero,Complex.normSq_one,one_pow]

end Phase

theorem Chart.flat {v : G → ℂ} [Fintype G] {y : G} (T : Chart v y)
    {z : G} (hz : v z ≠ 0) : Complex.normSq (v z) = Complex.normSq (v y) := by
  classical
  let fa : Fintype T.H := Fintype.ofFinite _
  let u : T.H := ⟨z-y,(T.live_iff z).mp hz⟩
  have he : v z = v y * T.phase.val u := by
    rw [← T.phase_value]
    exact congrArg v (add_sub_cancel y z).symm
  rw [he,map_mul,T.phase.val_unitary,mul_one]

namespace Model

variable [Fintype G] [Fintype B] (M : Model R G B) (ρ : R →+* K)

omit [Fintype B] in
theorem dual_zero {x : G} (h : M.ket x = 0) : M.dual x = 0 :=
  M.injective (by rw [M.adjoint,h,map_zero,star_zero])

theorem flat {x y : G} (hx : M.ket x ≠ 0) (hy : M.ket y ≠ 0) :
    M.ket x * M.dual x = M.ket y * M.dual y := by
  have hne (z : G) (h : M.ket z ≠ 0) : M.embed (M.ket z) ≠ 0 :=
    fun e => h (M.injective (e.trans (map_zero M.embed).symm))
  have T := M.chars.normalized_chart (fun z => M.embed (M.ket z)) M.norm M.test (hne y hy)
  apply M.injective
  rw [map_mul,map_mul,M.adjoint,M.adjoint,Complex.star_def,Complex.mul_conj,Complex.mul_conj]
  exact congrArg Complex.ofReal (T.flat (hne x hx))

theorem survives {x : G} (h : M.ket x ≠ 0) :
    ρ (M.ket x) ≠ 0 ∧ ρ (M.dual x) ≠ 0 := by
  obtain ⟨y,hw,hv⟩ := M.anchor ρ
  have hy : M.ket y ≠ 0 := fun e => hv (by rw [e,map_zero])
  apply mul_ne_zero_iff.mp
  rw [← map_mul,M.flat h hy,map_mul]
  exact mul_ne_zero hv hw

theorem paired : Paired (ρ ∘ M.ket) (ρ ∘ M.dual) := by
  constructor
  · intro z
    by_cases h : M.ket z = 0
    · simp only [Function.comp_apply,h,M.dual_zero h,map_zero]
    exact iff_of_true (M.survives ρ h).1 (M.survives ρ h).2
  · intro x y hx hy
    have hn (z : G) (h : (ρ ∘ M.ket) z ≠ 0) : M.ket z ≠ 0 :=
      fun he => h (by rw [Function.comp_apply,he,map_zero])
    simp only [Function.comp_apply,← map_mul,M.flat (hn x hx) (hn y hy)]

end Model

section Product

variable {ι : Type} [Fintype ι] [Fintype G] {A : ι → Type} [∀ i, AddCommGroup (A i)]
  (p : ∀ i, G →+ A i) (v w : ∀ i, A i → K)

/-- The dual contraction cannot vanish alone when each local pair is flat and
the registered ket has a quadratic chart on the local coordinate group. -/
theorem paired_product_live (hG : (Fintype.card G : K) ≠ 0)
    (hc : ∀ i, ∃ y, Chart (v i) y) (hp : ∀ i, Paired (v i) (w i))
    (h : (∑ z, ∏ i, v i (p i z)) ≠ 0) : (∑ z, ∏ i, w i (p i z)) ≠ 0 := by
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ht : ∀ i, Chart (v i ∘ p i) y := by
    intro i
    obtain ⟨z,T⟩ := hc i
    exact Chart.pull (p i) (T.recenter (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)))
  exact (Chart.product ht).dual_live (Paired.product (fun i => (hp i).pull (p i))) hG h

end Product

end Holant.Quadratic

