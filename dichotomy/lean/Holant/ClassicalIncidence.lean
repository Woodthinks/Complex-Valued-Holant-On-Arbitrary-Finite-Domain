import Holant.ClassicalKet

/-!
# The two concrete multiplication tables

Project matrix units into the original summands and take squared entries
of projected products. This encodes the full incidence relation, including
blocks of dimension greater than one. The commuting table is a second
contraction of this one, without choices of representatives.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix ClassicalSum
open scoped MatrixOrder ComplexOrder

variable {X S : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Zero S]

namespace Splitting

variable (P : Splitting X S)

def unit (i : X × X) : Op X := Matrix.single i.1 i.2 1

omit [Nonempty X] in
theorem expansion (A : Op X) :
    (∑ i : X × X, A i.1 i.2 • unit i) = A := by
  simp only [Fintype.sum_prod_type,unit,Matrix.smul_single,smul_eq_mul,mul_one]
  exact (Matrix.matrix_eq_sum_single A).symm

def component (s t u : S) (i j : X × X) :=
  P.proj u ((P.proj s (unit i))ᴴ * P.proj t (unit j))

def incidence (st : S × S) (u : S) :=
  ∑ p : (X × X) × (X × X) × (X × X),
    Complex.normSq (P.component st.1 st.2 u p.1 p.2.1 p.2.2.1 p.2.2.2)

omit [Nonempty X] in
theorem empty_cell (s t u : S) :
    P.incidence (s,t) u = 0 ↔ ∀ i j, P.component s t u i j = 0 := by
  constructor
  · intro hz i j
    ext x y
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun p : (X × X) × (X × X) × (X × X) =>
        Complex.normSq (P.component s t u p.1 p.2.1 p.2.2.1 p.2.2.2))
      (fun _ _ => Complex.normSq_nonneg _)).mp hz (i,j,x,y) (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp he
  · intro hz
    simp only [incidence,hz,Matrix.zero_apply,Complex.normSq_zero,Finset.sum_const_zero]

omit [Nonempty X] in
theorem incident (s t u : S) : P.incidence (s,t) u ≠ 0 ↔ P.Hits s t u := by
  constructor
  · intro hn
    by_contra h
    exact hn ((P.empty_cell s t u).mpr (fun i j => by
      by_contra hij
      exact h ⟨_,_,P.idem s (unit i),P.idem t (unit j),hij⟩))
  · rintro ⟨A,B,hA,hB,hn⟩ hz
    have he := (P.empty_cell s t u).mp hz
    unfold component at he
    apply hn
    unfold In at hA hB
    rw [← hA,← hB,← expansion A,← expansion B]
    simp only [map_sum,map_smul,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
      Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,he,smul_zero,
      Finset.sum_const_zero]

omit [Nonempty X] in
theorem positive (h : Tested P.incidence) : P.Positive := ⟨_,h,P.incident⟩

def productTable (s t u : S) :=
  ∑ r, P.incidence (s,0) r * P.incidence (r,t) u

def commuting (s t : S) :=
  ∑ u, P.productTable s t u * P.productTable t s u

end Splitting

namespace Lines

variable (T : Lines X S)

theorem inverse_entry (s u : S) : T.P.incidence (s,0) u ≠ 0 ↔ u = T.neg s := by
  have h : T.P.Hits s 0 (T.neg s) := by
    refine ⟨_,_,T.block s,T.P.identity,?_⟩
    rw [Matrix.mul_one,show T.P.proj _ _ = _ from T.neg_mem s]
    exact Matrix.conjTranspose_eq_zero.not.mpr (T.nz s)
  rw [T.P.incident]
  exact ⟨fun h' => T.P.single T.positive h h',fun he => he.symm ▸ h⟩

theorem product_entry (s t u : S) : T.P.incidence (T.neg s,t) u ≠ 0 ↔ u = T.op s t := by
  have h : T.P.Hits (T.neg s) t (T.op s t) := by
    refine ⟨_,_,T.neg_mem s,T.block t,?_⟩
    rw [Matrix.conjTranspose_conjTranspose,show T.P.proj _ _ = _ from T.multiply s t]
    exact T.left_ne s (T.nz t)
  rw [T.P.incident]
  exact ⟨fun h' => T.P.single T.positive h h',fun he => he.symm ▸ h⟩

theorem product_table (s t u : S) : T.P.productTable s t u ≠ 0 ↔ u = T.op s t := by
  unfold Splitting.productTable
  rw [Finset.sum_eq_single (T.neg s)]
  · rw [mul_ne_zero_iff,T.inverse_entry,T.product_entry,eq_self,true_and]
  · intro r _ hr
    rw [not_not.mp (mt (T.inverse_entry s r).mp hr),zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem commuting (s t : S) : T.P.commuting s t ≠ 0 ↔ T.op s t = T.op t s := by
  unfold Splitting.commuting
  rw [Finset.sum_eq_single (T.op s t)]
  · rw [mul_ne_zero_iff,T.product_table,T.product_table,eq_self,true_and]
  · intro u _ hu
    rw [not_not.mp (mt (T.product_table s t u).mp hu),zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem commutation (h : Tested T.P.commuting) : T.CommutationTest := ⟨_,h,T.commuting⟩

end Lines

namespace Splitting

variable (P : Splitting X S) (hp : Tested P.incidence) (hc : Tested P.commuting)

/-- A single comparison with the original label type S. -/
def projective :
    let T := P.lines (P.positive hp)
    let _ := T.group (T.commutation hc)
    Projective X S := by
  let T := P.lines (P.positive hp)
  exact T.projective (T.commutation hc)

end Splitting

end Holant.Pauli

