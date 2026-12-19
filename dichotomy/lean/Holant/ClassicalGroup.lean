import Holant.ClassicalLines

/-!
# Projective group law on the matrix labels

Associativity descends from ordinary multiplication. A tested commutation
table forces every pair of labels to commute projectively. The recovered
labels then carry an abelian group law.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix ClassicalSum
open scoped MatrixOrder ComplexOrder

variable {X S : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Zero S]

structure Lines (X S : Type) [Fintype X] [DecidableEq X] [Fintype S] [Zero S] where
  P : Splitting X S
  positive : P.Positive
  U : S → Op X
  block : ∀ s, P.In s (U s)
  unit : ∀ s, (U s)ᴴ * U s = 1

def Splitting.lines (P : Splitting X S) (h : P.Positive) : Lines X S where
  P := P
  positive := h
  U s := Classical.choose (P.unitary h s)
  block s := (Classical.choose_spec (P.unitary h s)).1
  unit s := (Classical.choose_spec (P.unitary h s)).2

namespace Lines

variable (T : Lines X S)

omit [Nonempty X] in
theorem otherUnit (s : S) : T.U s * (T.U s)ᴴ = 1 := mul_eq_one_comm.mp (T.unit s)

omit [Nonempty X] in
theorem left_ne (s : S) {A : Op X} (h : A ≠ 0) : T.U s * A ≠ 0 := by
  intro he
  apply h
  rw [← Matrix.one_mul A,← T.unit s,Matrix.mul_assoc,he,Matrix.mul_zero]

theorem nz (s : S) : T.U s ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : Op X) = 0 from (T.unit s).symm.trans (by rw [h,Matrix.mul_zero]))

omit [Nonempty X] in
theorem nonempty {A : Op X} (h : A ≠ 0) : ∃ s, T.P.proj s A ≠ 0 := by
  by_contra! hn
  exact h (by rw [← T.P.cover A]; exact Finset.sum_eq_zero (fun _ _ => hn _))

def neg (s : S) := Classical.choose (T.nonempty (Matrix.conjTranspose_eq_zero.not.mpr (T.nz s)))

def op (s t : S) := Classical.choose (T.nonempty (T.left_ne s (T.nz t)))

theorem neg_mem (s : S) : T.P.In (T.neg s) (T.U s)ᴴ := by
  have h : T.P.proj (T.neg s) (T.U s)ᴴ ≠ 0 :=
    Classical.choose_spec (T.nonempty (Matrix.conjTranspose_eq_zero.not.mpr (T.nz s)))
  have hit : T.P.Hits s 0 (T.neg s) :=
    ⟨_,_,T.block s,T.P.identity,by rw [Matrix.mul_one]; exact h⟩
  simpa only [Matrix.mul_one] using T.P.localized T.positive hit (T.block s) T.P.identity

theorem multiply (s t : S) : T.P.In (T.op s t) (T.U s * T.U t) := by
  have h : T.P.proj (T.op s t) (T.U s * T.U t) ≠ 0 :=
    Classical.choose_spec (T.nonempty (T.left_ne s (T.nz t)))
  have hit : T.P.Hits (T.neg s) t (T.op s t) :=
    ⟨_,_,T.neg_mem s,T.block t,by rw [Matrix.conjTranspose_conjTranspose]; exact h⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using
    T.P.localized T.positive hit (T.neg_mem s) (T.block t)

theorem product {s t : S} {A B : Op X} (h : T.P.In s A) (k : T.P.In t B) :
    T.P.In (T.op s t) (A * B) := by
  obtain ⟨c,rfl⟩ := T.P.one_line T.positive (T.block s) (T.nz s) h
  obtain ⟨d,rfl⟩ := T.P.one_line T.positive (T.block t) (T.nz t) k
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact T.P.fixed_smul (T.P.fixed_smul (T.multiply s t) d) c

theorem closed (s t : S) : ∃ c : ℂ, c ≠ 0 ∧ T.U s * T.U t = c • T.U (T.op s t) := by
  obtain ⟨c,hc⟩ := T.P.one_line T.positive (T.block _) (T.nz _) (T.multiply s t)
  exact ⟨c,fun h => T.left_ne s (T.nz t) (by rw [hc,h,zero_smul]),hc⟩

theorem left (s : S) : T.op 0 s = s := by
  have h := T.product T.P.identity (T.block s)
  rw [Matrix.one_mul] at h
  exact T.P.unique h (T.block s) (T.nz _)

theorem right (s : S) : T.op s 0 = s := by
  have h := T.product (T.block s) T.P.identity
  rw [Matrix.mul_one] at h
  exact T.P.unique h (T.block s) (T.nz _)

theorem inverse (s : S) : T.op (T.neg s) s = 0 := by
  have h := T.product (T.neg_mem s) (T.block s)
  rw [T.unit] at h
  exact T.P.unique h T.P.identity one_ne_zero

theorem assoc (s t u : S) : T.op (T.op s t) u = T.op s (T.op t u) := by
  have h := T.product (T.multiply s t) (T.block u)
  rw [Matrix.mul_assoc] at h
  exact T.P.unique h (T.product (T.block s) (T.multiply t u))
    (T.left_ne s (T.left_ne t (T.nz u)))

/-- The commutation predicate is a classical relation on the labels. -/
def CommutationTest : Prop :=
  ∃ M : S → S → ℝ, Tested M ∧ ∀ s t, M s t ≠ 0 ↔ T.op s t = T.op t s

theorem comm (h : T.CommutationTest) (s t : S) : T.op s t = T.op t s := by
  obtain ⟨M,hm,hc⟩ := h
  have hzero (u : S) := (hc 0 u).mpr ((T.left u).trans (T.right u).symm)
  exact (hc s t).mp (hm.rectangle (hzero 0) ((hc s 0).mpr ((T.right s).trans (T.left s).symm))
    (hzero t))

@[instance_reducible] def group (h : T.CommutationTest) : AddCommGroup S := by
  let _ : Add S := ⟨T.op⟩
  let _ : Neg S := ⟨T.neg⟩
  exact {
    zero := 0
    add := T.op
    neg := T.neg
    add_assoc := T.assoc
    zero_add := T.left
    add_zero := T.right
    neg_add_cancel := T.inverse
    add_comm := T.comm h
    nsmul := nsmulRec
    zsmul := zsmulRec
  }

theorem off_trace {s : S} (hs : s ≠ 0) : trace (T.U s) = 0 := by
  have h := T.P.other (T.block s) hs.symm
  rw [T.P.scalar] at h
  have he := (smul_eq_zero.mp h).resolve_right one_ne_zero
  exact (div_eq_zero_iff.mp he).resolve_right (Splitting.card_ne (X := X))

theorem orthogonal {s t : S} (h : s ≠ t) : trace ((T.U s)ᴴ * T.U t) = 0 := by
  by_contra hn
  have hit : T.P.Hits s t 0 := by
    refine ⟨_,_,T.block s,T.block t,?_⟩
    rw [T.P.scalar]
    exact smul_ne_zero (div_ne_zero hn (Splitting.card_ne (X := X))) one_ne_zero
  have hmem := T.product (T.block s)
    (T.P.localized T.positive hit (T.block s) (T.block t))
  rw [← Matrix.mul_assoc,T.otherUnit,Matrix.one_mul,T.right] at hmem
  exact h (T.P.unique hmem (T.block t) (T.nz t))

theorem trace_dual [DecidableEq S] (s t : S) :
    trace ((T.U s)ᴴ * T.U t) = if s = t then (Fintype.card X : ℂ) else 0 := by
  by_cases h : s = t
  · subst t
    simp only [T.unit,Matrix.trace_one,↓reduceIte]
  · simpa only [h,↓reduceIte] using T.orthogonal h

end Lines

end Holant.Pauli

