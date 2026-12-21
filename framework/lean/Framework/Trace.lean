import Holant.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Finiteness.Basic

/-! Trace radicals and finite tests on a matrix span. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Framework
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vanishing of positive moments forces nilpotence, in the ambient
dimension and with no assumption of diagonalizability. -/
theorem nilpotent_of_traces {A : Matrix ι ι ℂ}
    (h : ∀ k : ℕ, 0 < k → trace (A ^ k) = 0) : A ^ Fintype.card ι = 0 := by
  classical
  have allzero (x : ℂ) (hx : x ∈ A.charpoly.roots) : x = 0 := by
    by_contra hn
    have he := Spectrum.rootMultiplicity_eq_of_trace A (0 : Matrix ι ι ℂ)
      (by intro k hk; rw [h k hk, zero_pow hk.ne', trace_zero]) x hn
    have hx0 : x ∈ (0 : Matrix ι ι ℂ).charpoly.roots := by
      rw [← Multiset.count_pos, Polynomial.count_roots, ← he, ← Polynomial.count_roots]
      exact Multiset.count_pos.mpr hx
    simp [Matrix.charpoly_zero, hn] at hx0
  have roots := Multiset.eq_replicate_of_mem allzero
  have ch : A.charpoly = Polynomial.X ^ Fintype.card ι := by
    have hs := IsAlgClosed.splits A.charpoly
    rw [hs.eq_prod_roots_of_monic A.charpoly_monic, roots, Multiset.map_replicate,
      Multiset.prod_replicate, ← hs.natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, map_zero, sub_zero]
  have hh := A.aeval_self_charpoly
  rwa [ch, map_pow, Polynomial.aeval_X] at hh

theorem idempotent_of_trace_zero {E : Matrix ι ι ℂ}
    (he : IsIdempotentElem E) (hz : trace E = 0) : E = 0 := by
  apply IsNilpotent.eq_zero_of_isIdempotentElem he
  exact ⟨_, nilpotent_of_traces (fun _ hk => by rw [he.pow_eq hk.ne', hz])⟩

/-- A finite test set can always be chosen from the original transfers. -/
theorem trace_sample (S : Set (Matrix ι ι ℂ)) :
    ∃ T : Finset (Matrix ι ι ℂ), ↑T ⊆ S ∧
      ∀ X Y : Matrix ι ι ℂ, (∀ B ∈ T, trace (X*B) = trace (Y*B)) →
        ∀ B ∈ Submodule.span ℂ S, trace (X*B) = trace (Y*B) := by
  classical
  obtain ⟨T, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Submodule.span ℂ S))
  refine ⟨T, hs, fun X Y h B hB => ?_⟩
  rw [he] at hB
  induction hB using Submodule.span_induction with
  | mem M hm => exact h M hm
  | zero => rw [mul_zero, mul_zero]
  | add M N _ _ hM hN => rw [mul_add, mul_add, trace_add, trace_add, hM, hN]
  | smul a M _ hM => rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, hM]

namespace Visible

/-- The trace radical of a possibly nonunital subalgebra, such as the
span of the connected diagrams meeting a branching vertex. -/
def radical (J : Submodule ℂ (Matrix ι ι ℂ)) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {a | a ∈ J ∧ ∀ b ∈ J, trace (a*b) = 0}
  zero_mem' := ⟨J.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, g⟩
    exact ⟨J.add_mem hx hy, fun b hb => by rw [add_mul, trace_add, h b hb, g b hb, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx, h⟩
    exact ⟨J.smul_mem c hx, fun b hb => by rw [Matrix.smul_mul, trace_smul, h b hb, smul_zero]⟩

theorem pow_mem {J : Submodule ℂ (Matrix ι ι ℂ)}
    (mul : ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J) {a : Matrix ι ι ℂ} (ha : a ∈ J)
    {n : ℕ} (hn : 0 < n) : a^n ∈ J := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using ha
    | succ n => rw [pow_succ]; exact mul _ (ih (Nat.succ_pos _)) _ ha

theorem radical_nilpotent {J : Submodule ℂ (Matrix ι ι ℂ)}
    (mul : ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J) {a : Matrix ι ι ℂ}
    (ha : a ∈ radical J) : IsNilpotent a := by
  have hh : IsNilpotent (a^2) := by
    refine ⟨_, nilpotent_of_traces ?_⟩
    intro k hk
    rw [← pow_mul, show 2*k = (2*k-1)+1 by omega, pow_succ']
    exact ha.2 _ (pow_mem mul ha.1 (by omega))
  obtain ⟨k, hk⟩ := hh
  exact ⟨2*k, by rw [pow_mul, hk]⟩

theorem radical_trace_zero {J : Submodule ℂ (Matrix ι ι ℂ)}
    (mul : ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J) {a : Matrix ι ι ℂ}
    (ha : a ∈ radical J) : trace a = 0 :=
  isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_trace_of_isNilpotent (radical_nilpotent mul ha))

/-- The form descends even if the branching span has no unit. -/
theorem trace_eq_of_equiv {J : Submodule ℂ (Matrix ι ι ℂ)}
    (mul : ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J) {a b : Matrix ι ι ℂ}
    (h : a - b ∈ radical J) : trace a = trace b :=
  sub_eq_zero.mp (by rw [← trace_sub]; exact radical_trace_zero mul h)

/-- A two-sided ideal expressed in the ambient representation. -/
structure Branching (A : Subalgebra ℂ (Matrix ι ι ℂ))
    (J : Submodule ℂ (Matrix ι ι ℂ)) : Prop where
  sub : ∀ x ∈ J, x ∈ A
  left : ∀ x ∈ A, ∀ y ∈ J, x * y ∈ J
  right : ∀ x ∈ J, ∀ y ∈ A, x * y ∈ J

variable {A : Subalgebra ℂ (Matrix ι ι ℂ)} {J : Submodule ℂ (Matrix ι ι ℂ)}

theorem Branching.mul (h : Branching A J) : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J :=
  fun x hx => h.left x (h.sub x hx)

theorem Branching.radical_left (h : Branching A J) {y x : Matrix ι ι ℂ}
    (hy : y ∈ A) (hx : x ∈ radical J) : y * x ∈ radical J := by
  refine ⟨h.left _ hy _ hx.1, fun z hz => ?_⟩
  rw [← Matrix.trace_mul_cycle x z y, mul_assoc]
  exact hx.2 (z*y) (h.right _ hz _ hy)

theorem Branching.radical_right (h : Branching A J) {x y : Matrix ι ι ℂ}
    (hx : x ∈ radical J) (hy : y ∈ A) : x * y ∈ radical J := by
  refine ⟨h.right _ hx.1 _ hy, fun z hz => ?_⟩
  rw [mul_assoc]
  exact hx.2 (y*z) (h.left _ hy _ hz)

/-- A nonzero eigenvalue would make a scalar shift noninvertible.
The Jacobson condition supplies its left inverse inside the algebra. -/
theorem trace_of_jacobson (x : A) (hx : x ∈ Ring.jacobson A) (y : A) :
    trace (y.val * x.val) = 0 := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hx
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply Multiset.sum_eq_zero
  intro c hc
  by_contra ne
  have bad := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    (Polynomial.isRoot_of_mem_roots hc)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at bad
  obtain ⟨z, hz⟩ := hx ((-c⁻¹) • y)
  rw [Ideal.mem_bot, sub_eq_zero] at hz
  have e := congrArg (fun t : A => t.val) hz
  change z.val * ((-c⁻¹) • y.val) * x.val + z.val = 1 at e
  rw [Matrix.mul_smul, Matrix.smul_mul, neg_smul] at e
  apply bad
  apply IsUnit.of_mul_eq_one_right (c⁻¹ • z.val)
  rw [Matrix.smul_mul, mul_sub, Matrix.mul_smul, mul_one, smul_sub,
    inv_smul_smul₀ ne, ← mul_assoc]
  rwa [sub_eq_neg_add]

/-- Lemma 5.2. Intersecting the ambient Jacobson radical with the
branching ideal gives precisely the kernel of the restricted trace form. -/
theorem radical_iff_jacobson (h : Branching A J) (x : A) :
    x.val ∈ radical J ↔ x.val ∈ J ∧ x ∈ Ring.jacobson A := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hn : IsNilpotent (-y * x) := by
      obtain ⟨n, hn⟩ := radical_nilpotent h.mul (h.radical_left (-y).property hx)
      exact ⟨n, Subtype.ext hn⟩
    obtain ⟨z, hz⟩ := hn.isUnit_one_sub.exists_left_inv
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, add_comm]
    have e : (1 : A) - -y * x = 1 + y * x := by
      apply Subtype.ext
      change (1 : Matrix ι ι ℂ) - (-y.val)*x.val = 1 + y.val*x.val
      rw [Matrix.neg_mul, sub_neg_eq_add]
    simpa only [e, _root_.mul_add, mul_one] using hz
  · rintro ⟨hx, hj⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [Matrix.trace_mul_comm]
    exact trace_of_jacobson x hj ⟨y, h.sub y hy⟩

end Visible
end Holant.Framework
