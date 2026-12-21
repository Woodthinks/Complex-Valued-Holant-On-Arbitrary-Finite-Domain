import Framework.Trace
import Holant.Orders
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Finiteness over a common number field

A torsion monoid is separated by finitely many trace tests. The entries
of the inputs need not lie in a finitely generated *monoid*. A common
field of finite degree is enough for the uniform bound on traces.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Framework.Torsion
open Matrix Polynomial Module
open scoped IntermediateField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Period (X : Matrix ι ι ℂ) : Prop := ∃ k : ℕ, 0 < k ∧ X^k = 1

theorem period_one : Period (1 : Matrix ι ι ℂ) :=
  ⟨1, Nat.one_pos, pow_one _⟩

theorem Period.pow {X : Matrix ι ι ℂ} (h : Period X) (n : ℕ) : Period (X^n) := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, hk, by rw [← pow_mul, Nat.mul_comm, pow_mul, e, one_pow]⟩

/-- The cyclic average projects onto the fixed vectors. If all traces
are maximal, its complementary idempotent has trace zero. -/
theorem Period.eq_one {X : Matrix ι ι ℂ} (h : Period X)
    (t : ∀ k : ℕ, trace (X ^ k) = trace (1 : Matrix ι ι ℂ)) : X = 1 := by
  obtain ⟨n, hn, e⟩ := h
  let P := (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, X ^ i
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have fix : X * P = P := by
    have z := mul_geom_sum X n
    rw [e, sub_self, sub_mul, one_mul, sub_eq_zero] at z
    unfold P
    rw [Matrix.mul_smul, z]
  have fixpow (i : ℕ) : X^i * P = P := by
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ', mul_assoc, ih, fix]
  have proj : IsIdempotentElem P := by
    change ((n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, X^i) * P = P
    rw [Matrix.smul_mul, Matrix.sum_mul]
    simp only [fixpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ nz]
  have tr : trace (1 - P) = 0 := by
    unfold P
    rw [trace_sub, trace_smul, trace_sum]
    simp only [t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ nz, sub_self]
  have pe := sub_eq_zero.mp (idempotent_of_trace_zero proj.one_sub tr)
  rw [← pe, mul_one] at fix
  exact fix

theorem root_pow_one {A : Matrix ι ι ℂ} (h : Period A)
    {z : ℂ} (hz : z ∈ A.charpoly.roots) : ∃ k : ℕ, 0 < k ∧ z^k = 1 := by
  obtain ⟨k, hk, he⟩ := h
  have e := spectrum.pow_mem_pow A k
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz))
  rw [he, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_one,
    Polynomial.IsRoot.def, eval_pow, eval_sub, eval_X, eval_one] at e
  exact ⟨k, hk, sub_eq_zero.mp (eq_zero_of_pow_eq_zero e)⟩

variable (K : Type*) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

def limit (K : Type*) [Field K] [CharZero K] (d : ℕ) :=
  (2 * (Module.finrank ℚ K * d)^2).factorial

theorem uniform_root {M : Matrix ι ι K} (h : Period (M.map (algebraMap K ℂ)))
    {z : ℂ} (hz : z ∈ (M.map (algebraMap K ℂ)).charpoly.roots) :
    z ^ limit K (Fintype.card ι) = 1 := by
  obtain ⟨hi, hd⟩ := Orders.root_degree M hz
  let _ : FiniteDimensional K K⟮z⟯ := IntermediateField.adjoin.finiteDimensional hi
  let _ : FiniteDimensional ℚ K⟮z⟯ := FiniteDimensional.trans ℚ K K⟮z⟯
  let a : K⟮z⟯ := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  let f : K⟮z⟯ →ₐ[ℚ] ℂ := (K⟮z⟯).val.restrictScalars ℚ
  have hm : minpoly ℚ z = minpoly ℚ a := minpoly.algHom_eq f f.injective a
  have deg : (minpoly ℚ z).natDegree ≤ finrank ℚ K * Fintype.card ι := by
    rw [hm]
    refine (minpoly.natDegree_le a).trans ?_
    rw [← Module.finrank_mul_finrank ℚ K K⟮z⟯]
    exact Nat.mul_le_mul_left _ hd
  obtain ⟨hp, hb⟩ := Orders.torsion_order_le z _ deg (root_pow_one h hz)
  obtain ⟨m, he⟩ := Nat.dvd_factorial hp hb
  rw [limit, he, pow_mul, pow_orderOf_eq_one, one_pow]

theorem uniform_period {M : Matrix ι ι K} (h : Period (M.map (algebraMap K ℂ))) :
    (M.map (algebraMap K ℂ)) ^ limit K (Fintype.card ι) = 1 := by
  apply (h.pow _).eq_one
  obtain ⟨x, hx, roots⟩ := Spectrum.exists_traceSpectrum (M.map (algebraMap K ℂ))
  have e (i : ι) : x i ^ limit K (Fintype.card ι) = 1 := by
    apply uniform_root K h
    rw [roots, Multiset.mem_map]
    exact ⟨i, Finset.mem_univ _, rfl⟩
  intro k
  rw [← pow_mul, hx]
  simp only [pow_mul, e, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Matrix.trace_one]

def Defined (K : Type*) [Field K] [Algebra K ℂ] (A : Matrix ι ι ℂ) : Prop :=
  ∃ B : Matrix ι ι K, B.map (algebraMap K ℂ) = A

theorem finite_traces (S : Set (Matrix ι ι ℂ))
    (coeff : ∀ A ∈ S, Defined K A) (per : ∀ A ∈ S, Period A) :
    (trace '' S).Finite := by
  classical
  let p : Polynomial ℂ := X ^ limit K (Fintype.card ι) - C 1
  let T := {z | p.IsRoot z}
  have ht : T.Finite := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (Nat.factorial_pos _) _)
  let _ : Finite T := ht.to_subtype
  apply (Set.finite_range (fun v : ι → T => ∑ i, (v i).val)).subset
  rintro _ ⟨A, ha, rfl⟩
  obtain ⟨M, rfl⟩ := coeff A ha
  obtain ⟨v, hv, hr⟩ := Spectrum.exists_traceSpectrum (M.map (algebraMap K ℂ))
  have mem (i) : v i ∈ T := by
    have e : v i ∈ (M.map (algebraMap K ℂ)).charpoly.roots := by
      rw [hr, Multiset.mem_map]
      exact ⟨i, Finset.mem_univ _, rfl⟩
    change p.IsRoot (v i)
    unfold p
    rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
      uniform_root K (per _ ha) e, sub_self]
  refine ⟨fun i => ⟨v i, mem i⟩, ?_⟩
  simpa only [pow_one] using (hv 1).symm


/-- A finite list of right contexts distinguishes the whole torsion monoid. -/
theorem separating (S : Submonoid (Matrix ι ι ℂ)) (per : ∀ A ∈ S, Period A) :
    ∃ (T : Finset (Matrix ι ι ℂ)) (f : S → T → ↥(trace '' (S : Set (Matrix ι ι ℂ)))),
      Function.Injective f := by
  classical
  let V := trace '' (S : Set (Matrix ι ι ℂ))
  obtain ⟨T, ht, test⟩ := trace_sample (S : Set (Matrix ι ι ℂ))
  let f : S → T → V := fun X B => ⟨trace (X.val * B.val),
    ⟨_, S.mul_mem X.property (ht B.property), rfl⟩⟩
  refine ⟨T,f,?_⟩
  intro X Y e
  have same : ∀ B ∈ S, trace (X.val*B) = trace (Y.val*B) := by
    intro B hB
    apply test _ _ _ B (Submodule.subset_span hB)
    intro b hb
    exact congrArg Subtype.val (congrFun e ⟨b,hb⟩)
  obtain ⟨k, hk, hp⟩ := per _ Y.property
  let Z := Y.val ^ (k-1)
  have zm : Z ∈ S := S.pow_mem Y.property _
  have yz : Y.val * Z = 1 := by
    unfold Z
    rw [← pow_succ', Nat.sub_add_cancel hk, hp]
  have zy : Z * Y.val = 1 := by
    unfold Z
    rw [← pow_succ, Nat.sub_add_cancel hk, hp]
  have xm := S.mul_mem X.property zm
  have xz : X.val * Z = 1 := by
    apply (per _ xm).eq_one
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ', mul_assoc, same _ (S.mul_mem zm (S.pow_mem xm _)),
        ← mul_assoc, yz, one_mul, ih]
  apply Subtype.ext
  calc
    X.val = X.val * (Z * Y.val) := by rw [zy, mul_one]
    _ = Y.val := by rw [← mul_assoc, xz, one_mul]

/-- Torsion forces finiteness of the whole monoid. A finite list of
ordinary right contexts separates its elements by traces. -/
theorem finite (S : Submonoid (Matrix ι ι ℂ))
    (coeff : ∀ A ∈ S, Defined K A) (per : ∀ A ∈ S, Period A) :
    (S : Set (Matrix ι ι ℂ)).Finite := by
  classical
  have ft := finite_traces K (S : Set (Matrix ι ι ℂ)) coeff per
  let V := trace '' (S : Set (Matrix ι ι ℂ))
  let _ : Finite V := ft.to_subtype
  obtain ⟨T,f,h⟩ := separating S per
  exact Set.finite_coe_iff.mp (Finite.of_injective f h)

end Holant.Framework.Torsion
