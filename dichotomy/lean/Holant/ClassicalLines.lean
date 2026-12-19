import Holant.ClassicalPositive
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp

/-!
# Formation of matrix lines from matched positive tables

A splitting supplies mutually annihilating projections on a full matrix
space, with the normalized trace as its identity block. The tested table
records the nonzero components of products AᴴB. Rectangularity forces every
occupied block to consist of one line of scalar multiples of a unitary.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix ClassicalSum
open scoped MatrixOrder ComplexOrder

variable {X S : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype S] [Zero S]

/-- Coordinates in the initial splitting. The ranks of the projections
are unrestricted. -/
structure Splitting (X S : Type) [Fintype X] [DecidableEq X] [Fintype S] [Zero S] where
  proj : S → Op X →ₗ[ℂ] Op X
  cover : ∀ A, ∑ s, proj s A = A
  idem : ∀ s A, proj s (proj s A) = proj s A
  disjoint : ∀ s t, s ≠ t → ∀ A, proj s (proj t A) = 0
  live : ∀ s, ∃ A, proj s A ≠ 0
  scalar : ∀ A, proj 0 A = (trace A / (Fintype.card X : ℂ)) • (1 : Op X)

namespace Splitting

variable (P : Splitting X S)

def In (s : S) (A : Op X) := P.proj s A = A

def Hits (s t u : S) := ∃ A B, P.In s A ∧ P.In t B ∧ P.proj u (Aᴴ * B) ≠ 0

/-- A tested nonnegative table whose support is the multiplication relation. -/
def Positive : Prop :=
  ∃ M : S × S → S → ℝ, Tested M ∧ ∀ s t u, M (s,t) u ≠ 0 ↔ P.Hits s t u

omit [DecidableEq X] in
theorem card_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

theorem identity : P.In 0 1 := by
  unfold In
  rw [P.scalar,Matrix.trace_one,div_self (card_ne (X := X)),one_smul]

omit [Nonempty X] in
theorem active (s : S) : ∃ A, P.In s A ∧ A ≠ 0 := by
  obtain ⟨A,hA⟩ := P.live s
  exact ⟨_,P.idem s A,hA⟩

omit [Nonempty X] in
theorem fixed_smul {s : S} {A : Op X} (h : P.In s A) (c : ℂ) : P.In s (c • A) := by
  unfold In at *
  rw [map_smul,h]

omit [Nonempty X] in
theorem other {s t : S} {A : Op X} (h : P.In s A) (hne : t ≠ s) :
    P.proj t A = 0 := by
  have he := P.disjoint t s hne A
  rwa [show P.proj s A = A from h] at he

omit [Nonempty X] in
theorem unique {s t : S} {A : Op X} (h : P.In s A) (k : P.In t A) (ha : A ≠ 0) :
    s = t := by
  by_contra hn
  exact ha (Eq.trans (Eq.symm h) (P.other k hn))

theorem identity_row (s t : S) : P.Hits 0 s t ↔ t = s := by
  constructor
  · rintro ⟨A,B,hA,hB,hn⟩
    by_contra h
    have he : A = (trace A / (Fintype.card X : ℂ)) • (1 : Op X) :=
      Eq.trans (Eq.symm hA) (P.scalar A)
    apply hn
    rw [he,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      map_smul,P.other hB h,smul_zero]
  · rintro rfl
    obtain ⟨B,hB,hb⟩ := P.active t
    refine ⟨1,B,P.identity,hB,?_⟩
    rw [Matrix.conjTranspose_one,Matrix.one_mul,show P.proj _ B = B from hB]
    exact hb

theorem diagonal_hit (s : S) : P.Hits s s 0 := by
  obtain ⟨A,hA,ha⟩ := P.active s
  refine ⟨A,A,hA,hA,?_⟩
  rw [P.scalar]
  exact smul_ne_zero (div_ne_zero
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr ha) (card_ne (X := X))) one_ne_zero

variable (hp : P.Positive)

include hp in
theorem single {s t u v : S} (hu : P.Hits s t u) (hv : P.Hits s t v) : v = u := by
  obtain ⟨M,hm,hs⟩ := hp
  have hi := (hs 0 u u).mpr ((P.identity_row u u).mpr rfl)
  exact (P.identity_row u v).mp ((hs 0 u v).mp
    (hm.rectangle ((hs s t u).mpr hu) hi ((hs s t v).mpr hv)))

include hp in
theorem localized {s t u : S} {A B : Op X} (hu : P.Hits s t u)
    (hA : P.In s A) (hB : P.In t B) : P.In u (Aᴴ * B) := by
  unfold In
  have he := P.cover (Aᴴ * B)
  rw [Finset.sum_eq_single u] at he
  · exact he
  · intro v _ hv
    by_contra hn
    exact hv (P.single hp hu ⟨A,B,hA,hB,hn⟩)
  · exact fun h => (h (Finset.mem_univ _)).elim

include hp in
theorem scalar_product {s : S} {A B : Op X} (hA : P.In s A) (hB : P.In s B) :
    Aᴴ * B = (trace (Aᴴ * B) / (Fintype.card X : ℂ)) • (1 : Op X) :=
  Eq.trans (Eq.symm (P.localized hp (P.diagonal_hit s) hA hB)) (P.scalar _)

/-- The inverse is the adjoint scaled by the inverse squared length. -/
def inverse (A : Op X) := (trace (Aᴴ * A) / (Fintype.card X : ℂ))⁻¹ • Aᴴ

include hp in
theorem inverse_left {s : S} {A : Op X} (hA : P.In s A) (ha : A ≠ 0) :
    inverse A * A = 1 := by
  have hn := div_ne_zero (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr ha)
    (card_ne (X := X))
  unfold inverse
  rw [Matrix.smul_mul]
  conv_lhs => rhs; rw [P.scalar_product hp hA hA]
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul]

include hp in
theorem inverse_right {s : S} {A : Op X} (hA : P.In s A) (ha : A ≠ 0) :
    A * inverse A = 1 := mul_eq_one_comm.mp (P.inverse_left hp hA ha)

include hp in
theorem one_line {s : S} {A B : Op X} (hA : P.In s A) (ha : A ≠ 0) (hB : P.In s B) :
    ∃ c : ℂ, B = c • A := by
  have he : B = A * (inverse A * B) := by
    rw [← Matrix.mul_assoc,P.inverse_right hp hA ha,Matrix.one_mul]
  unfold inverse at he
  rw [Matrix.smul_mul,P.scalar_product hp hA hB,smul_smul,Matrix.mul_smul,Matrix.mul_one] at he
  exact ⟨_,he⟩


include hp in
theorem unitary (s : S) : ∃ A, P.In s A ∧ Aᴴ * A = 1 := by
  obtain ⟨A,hA,ha⟩ := P.active s
  let c := trace (Aᴴ * A) / (Fintype.card X : ℂ)
  have hc : c ≠ 0 := div_ne_zero
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr ha) (card_ne (X := X))
  have hpos : 0 ≤ c := div_nonneg (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    (Nat.cast_nonneg _)
  obtain ⟨hre,him⟩ := Complex.nonneg_iff.mp hpos
  let r := Real.sqrt c.re
  have hs : (r : ℂ) ^ 2 = c := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hre]
    exact Complex.ext rfl him
  refine ⟨(r : ℂ)⁻¹ • A,P.fixed_smul hA _,?_⟩
  have he : Aᴴ * A = c • (1 : Op X) := P.scalar_product hp hA hA
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← pow_two,inv_pow,hs,
    inv_mul_cancel₀ hc,one_smul]

include hp in
/-- Every nonzero member of a block can be chosen as a basis representative. -/
theorem basis (U : S → Op X) (hu : ∀ s, P.In s (U s)) (hn : ∀ s, U s ≠ 0) :
    ∃ E : Module.Basis S ℂ (Op X), ∀ s, E s = U s := by
  classical
  have hli : LinearIndependent ℂ U := by
    rw [Fintype.linearIndependent_iff]
    intro c h s
    have he := congrArg (P.proj s) h
    rw [map_sum,map_zero,Finset.sum_eq_single s] at he
    · rw [map_smul,show P.proj s (U s) = U s from hu s] at he
      exact (smul_eq_zero.mp he).resolve_right (hn s)
    · intro t _ ht
      rw [map_smul,P.other (hu t) ht.symm,smul_zero]
    · exact fun h => (h (Finset.mem_univ s)).elim
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range U) := by
    intro A _
    rw [← P.cover A]
    apply Submodule.sum_mem
    intro s _
    obtain ⟨c,hc⟩ := P.one_line hp (hu s) (hn s) (P.idem s A)
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩)
  exact ⟨Module.Basis.mk hli hsp,by intro s; simp⟩

include hp in
theorem cardinality : Fintype.card S = (Fintype.card X)^2 := by
  choose U hu hn using P.active
  obtain ⟨E,_⟩ := P.basis hp U hu hn
  rw [← Module.finrank_eq_card_basis E,Module.finrank_matrix,Module.finrank_self,
    mul_one,pow_two]

end Splitting

end Holant.Pauli

