import Holant.Integral
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Finite-field evaluation of squarefree residues

For a finite field K and a squarefree polynomial g over K, projection
to the distinct normalized irreducible factors gives a ring equivalence.
Consequently each reduced Holant instance can be evaluated on the original
graph over finite fields, then recombined in the polynomial quotient.
-/

set_option autoImplicit false

noncomputable section

namespace Holant.Residues

open UniqueFactorizationMonoid

section Factors

variable {K : Type} [Field K] [DecidableEq K] {g : Polynomial K}

/-- One copy for each normalized irreducible factor, without multiplicity. -/
abbrev Factor (g : Polynomial K) := ↥(primeFactors g)

theorem factor_irreducible (q : Factor g) : Irreducible q.val :=
  irreducible_of_normalized_factor _ (mem_primeFactors.mp q.property)

theorem factor_dvd (q : Factor g) : q.val ∣ g :=
  dvd_of_mem_normalizedFactors (mem_primeFactors.mp q.property)

theorem factor_field (q : Factor g) : IsField (AdjoinRoot q.val) :=
  AdjoinRoot.isField_iff_irreducible.mpr (factor_irreducible q)

/-- Quotient map to one field factor. -/
def project (q : Factor g) : AdjoinRoot g →+* AdjoinRoot q.val :=
  AdjoinRoot.lift (algebraMap K (AdjoinRoot q.val)) (AdjoinRoot.root q.val) (by
    rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact factor_dvd q)

@[simp] theorem project_mk (q : Factor g) (w : Polynomial K) :
    project q (AdjoinRoot.mk g w) = AdjoinRoot.mk q.val w := by
  rw [project, AdjoinRoot.lift_mk, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

/-- Vanishing in every factor implies divisibility by g itself when it is
squarefree. This is the only place the multiplicities matter. -/
theorem dvd_of_factors (hg : Squarefree g) {w : Polynomial K}
    (hw : ∀ q : Factor g, q.val ∣ w) : g ∣ w := by
  by_cases h : w = 0
  · rw [h]
    exact dvd_zero _
  refine dvd_trans (hg.isRadical.dvd_radical hg.ne_zero) ?_
  apply (radical_dvd_iff_primeFactors_subset h).mpr
  intro q hq
  rw [mem_primeFactors, mem_normalizedFactors_iff' h]
  exact ⟨factor_irreducible ⟨q,hq⟩,
    normalize_normalized_factor _ (mem_primeFactors.mp hq), hw ⟨q,hq⟩⟩

theorem ext (hg : Squarefree g) {x y : AdjoinRoot g}
    (h : ∀ q : Factor g, project q x = project q y) : x = y := by
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective y
  apply AdjoinRoot.mk_eq_mk.mpr
  apply dvd_of_factors hg
  intro q
  apply AdjoinRoot.mk_eq_mk.mp
  simpa only [project_mk] using h q

theorem factor_degrees (hg : Squarefree g) :
    ∑ q : Factor g, q.val.natDegree = g.natDegree := by
  have he : (radical g).natDegree = g.natDegree := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_of_dvd radical_dvd_self hg.ne_zero
    · exact Polynomial.natDegree_le_of_dvd (hg.isRadical.dvd_radical hg.ne_zero)
        (mt (fun h => (radical_associated hg.isRadical hg.ne_zero).eq_zero_iff.mp h)
          hg.ne_zero)
  rw [← he, radical, ← Finset.prod_coe_sort]
  exact (Polynomial.natDegree_prod _ _ (fun q _ => (factor_irreducible q).ne_zero)).symm

omit [DecidableEq K] in
theorem quotient_card (h : g ≠ 0) : Nat.card (AdjoinRoot g) = Nat.card K ^ g.natDegree := by
  let : Module.Finite K (AdjoinRoot g) := Module.Finite.of_basis (AdjoinRoot.powerBasis h).basis
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis h).finrank,
    AdjoinRoot.powerBasis_dim]


theorem factor_count (hg : Squarefree g) : Fintype.card (Factor g) ≤ g.natDegree := by
  rw [← factor_degrees hg]
  calc
    _ = ∑ _q : Factor g, (1 : ℕ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hm := Polynomial.monic_normalize (factor_irreducible q).ne_zero
      rw [normalize_normalized_factor _ (mem_primeFactors.mp q.property)] at hm
      exact hm.natDegree_pos.mpr (factor_irreducible q).ne_one

variable [Finite K]

omit [DecidableEq K] in
theorem quotient_finite (h : g ≠ 0) : Finite (AdjoinRoot g) := by
  let : Module.Finite K (AdjoinRoot g) := Module.Finite.of_basis (AdjoinRoot.powerBasis h).basis
  exact Module.finite_of_finite K

theorem factor_finite (q : Factor g) : Finite (AdjoinRoot q.val) :=
  quotient_finite (factor_irreducible q).ne_zero

theorem projection_bijective (hg : Squarefree g) :
    Function.Bijective (RingHom.pi (fun q : Factor g => project q)) := by
  let : Finite (AdjoinRoot g) := quotient_finite hg.ne_zero
  let : ∀ q : Factor g, Finite (AdjoinRoot q.val) := fun q => factor_finite q
  let : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  let : ∀ q : Factor g, Fintype (AdjoinRoot q.val) := fun q => Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y h => ext hg (fun q => congrFun h q), ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, quotient_card hg.ne_zero,
    Nat.card_pi]
  calc
    _ = ∏ q : Factor g, Nat.card K ^ q.val.natDegree := by
      rw [Finset.prod_pow_eq_pow_sum, factor_degrees hg]
    _ = _ := Finset.prod_congr rfl fun q _ => (quotient_card (factor_irreducible q).ne_zero).symm

def decompose (hg : Squarefree g) : AdjoinRoot g ≃+* (∀ q : Factor g, AdjoinRoot q.val) :=
  RingEquiv.ofBijective (RingHom.pi fun q : Factor g => project q) (projection_bijective hg)

end Factors

section Evaluation

open Integral Reconstruction

variable {D : Type} [DecidableEq D] {F : Alphabet D} (T : Model F)

/-- Reduction of the fixed defining polynomial. -/
abbrev reduced (p : ℕ) := T.poly.map (Int.castRingHom (ZMod p))

variable {p : ℕ} [Fact p.Prime]

theorem reduction_degree : (reduced T p).natDegree = T.poly.natDegree :=
  T.monic.natDegree_map _

theorem number_of_fields (hs : Squarefree (reduced T p)) :
    Fintype.card (Factor (K := ZMod p) (reduced T p)) ≤ T.poly.natDegree :=
  (factor_count (K := ZMod p) hs).trans_eq (reduction_degree T)

theorem field_size (q : Factor (K := ZMod p) (reduced T p)) :
    Nat.card (AdjoinRoot q.val) = p ^ q.val.natDegree ∧
    Nat.card (AdjoinRoot q.val) ≤ p ^ T.poly.natDegree := by
  rw [quotient_card (factor_irreducible q).ne_zero, Nat.card_zmod]
  refine ⟨rfl, Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_⟩
  have h := Polynomial.natDegree_le_of_dvd (factor_dvd q) (T.monic.map _).ne_zero
  exact h.trans_eq (reduction_degree T)

/-- Table obtained by reducing each vertex entry and passing to one field. -/
def fieldTable (q : Factor (K := ZMod p) (reduced T p)) (i : F.Label) (x : Fin (F.degree i) → D) :
    AdjoinRoot q.val :=
  project q (AdjoinRoot.map (Int.castRingHom (ZMod p)) T.poly _ dvd_rfl (T.table i x))

variable [Fintype D]

def fieldValue (G : Instance F) (q : Factor (K := ZMod p) (reduced T p)) : AdjoinRoot q.val :=
  G.graph.eval (fieldTable T q) Empty.elim

theorem project_residue (G : Instance F) (q : Factor (K := ZMod p) (reduced T p)) :
    project q (T.residue G p) = fieldValue T G q := by
  unfold Model.residue fieldValue Wiring.eval Wiring.term fieldTable
  rw [map_sum]
  simp only [map_prod]

theorem residue_unique (G : Instance F) (hs : Squarefree (reduced T p)) (z : T.Residue p) :
    z = T.residue G p ↔ ∀ q : Factor (K := ZMod p) (reduced T p), project q z = fieldValue T G q := by
  constructor
  · rintro rfl q
    exact project_residue T G q
  · exact fun h => ext (K := ZMod p) hs fun q => (h q).trans (project_residue T G q).symm

/-- Inverse polynomial CRT applied to the field contractions. -/
theorem recombine (G : Instance F) (hs : Squarefree (reduced T p)) :
    (decompose (K := ZMod p) hs).symm (fun q => fieldValue T G q) = T.residue G p := by
  refine (decompose (K := ZMod p) hs).symm_apply_eq.mpr ?_
  funext q
  exact (project_residue T G q).symm


/-- Recombine only the finitely many primes used by the global decoder. -/
def fieldResidues (G : Instance F) (B : ℕ)
    (hs : ∀ p ∈ goodPrimes (T.bits G B) B, Squarefree (reduced T p))
    (p : ℕ) : T.Residue p :=
  if hp : p ∈ goodPrimes (T.bits G B) B then
    let : Fact p.Prime := ⟨(goodPrimes_mem hp).2.1⟩
    (decompose (K := ZMod p) (hs p hp)).symm (fun q => fieldValue T G q)
  else 0

theorem fieldResidues_correct (G : Instance F) (B : ℕ)
    (hs : ∀ p ∈ goodPrimes (T.bits G B) B, Squarefree (reduced T p))
    (p : ℕ) (hp : p ∈ goodPrimes (T.bits G B) B) :
    fieldResidues T G B hs p = T.residue G p := by
  let : Fact p.Prime := ⟨(goodPrimes_mem hp).2.1⟩
  rw [fieldResidues, dite_eq_left hp]
  exact recombine T G (hs p hp)

/-- Passage from finite-field Holant contractions to the original complex
partition function through polynomial and then integer CRT. -/
theorem recover_from_fields (G : Instance F) (hn : 0 < G.vertices) (B : ℕ) (hB : B ≠ 0)
    (hs : ∀ p ∈ goodPrimes (T.bits G B) B, Squarefree (reduced T p)) :
    T.answer G B (fieldResidues T G B hs) = partition G :=
  T.answer_correct G hn B hB _ (fieldResidues_correct T G B hs)

end Evaluation

section GoodReduction

open Integral Reconstruction Polynomial

variable {D : Type} [DecidableEq D] {F : Alphabet D} (T : Model F)

/-- Up to sign the discriminant of the defining monic polynomial. -/
def exceptional : ℤ := T.poly.resultant (derivative T.poly)

theorem exceptional_ne : exceptional T ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hi : Function.Injective φ := Int.cast_injective
  have hir : Irreducible (T.poly.map φ) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast T.monic.isPrimitive).mp T.irreducible
  have h := resultant_ne_zero _ _ hir.separable
  rw [derivative_map, natDegree_map_eq_of_injective hi,
    natDegree_map_eq_of_injective hi, resultant_map_map] at h
  exact fun e => h (by rw [show T.poly.resultant (derivative T.poly) = 0 from e, map_zero])

theorem good_reduction {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ (exceptional T).natAbs) :
    Squarefree (reduced T p) := by
  let φ := Int.castRingHom (ZMod p)
  have hne : φ (exceptional T) ≠ 0 :=
    fun e => hp (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant T.poly (derivative T.poly)
    le_rfl le_rfl (Or.inl T.degree_pos.ne')
  have h := congrArg (Polynomial.map φ) he
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at h
  apply Polynomial.Separable.squarefree
  let c := C (φ (exceptional T))⁻¹
  refine ⟨c * a.map φ, c * b.map φ, ?_⟩
  change c * a.map φ * T.poly.map φ + c * b.map φ * derivative (T.poly.map φ) = 1
  rw [derivative_map, mul_assoc, mul_assoc c, ← mul_add, mul_comm (a.map φ), mul_comm (b.map φ), h]
  change C (φ (exceptional T))⁻¹ * C (φ (exceptional T)) = 1
  rw [← C_mul, inv_mul_cancel₀ hne, C_1]

theorem sieve_squarefree (h : ℕ) (p : ℕ)
    (hp : p ∈ goodPrimes h (exceptional T).natAbs) : Squarefree (reduced T p) := by
  let : Fact p.Prime := ⟨(goodPrimes_mem hp).2.1⟩
  exact good_reduction T (goodPrimes_mem hp).2.2

variable [Fintype D]

theorem exact_from_fields (G : Instance F) (hn : 0 < G.vertices) :
    T.answer G (exceptional T).natAbs
      (fieldResidues T G (exceptional T).natAbs (sieve_squarefree T _)) = partition G :=
  recover_from_fields T G hn _ (Int.natAbs_ne_zero.mpr (exceptional_ne T)) _

end GoodReduction

end Holant.Residues

end
