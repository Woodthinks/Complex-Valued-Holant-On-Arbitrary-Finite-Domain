import Holant.ResidueIntrinsicAlphabet

/-! Lifting a legal product with its prescribed support, and transferring
the two nonvanishing tests on which the unlabelled search depends. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}


namespace IntrinsicRow
variable {active : I → Prop} (E : ∀ i,Entry ν (C i) (active i))

open Observation Bundle Quadratic.Follows
variable {s : Finset I} {j : I} {A : ∀ i,EndAt D K i} {h : Ready f}
    (R : Coefficients ν f C)

def Tests (f : Config D → ℂ) : Prop :=
  ∀ P : ∀ i,Op (D i),(∀ i,(E i).Mark (P i)) → Follows f (star f) (Weyl.kron P)

omit [Fintype I] in
theorem supported_lift (ok : (alphabet E).Valid A) (away : ∀ i,i ∉ s → A i = 1) :
    ∃ (M : ∀ i,EndAt D ν.A i) (P : ∀ i,Op (D i)),
      (fun i => (M i).map ν.reduce) = A ∧ Coefficients.acts ν C M P ∧
      (∀ i,(E i).Mark (P i)) ∧ (∀ i,i ∉ s → P i = 1) := by
  have ex (i : I) : ∃ (N : EndAt D ν.A i) (Q : Op (D i)),
      (N.map ν.reduce = A i) ∧ N.map ν.A.subtype * C i = C i * Q ∧ (E i).Mark Q ∧
        (i ∉ s → Q = 1) := by
    by_cases hi : i ∈ s
    · obtain ⟨N,Q,e,a,m⟩ := ok i
      exact ⟨N,Q,e,a,m,fun hn => (hn hi).elim⟩
    refine ⟨1,1,?_,?_,(E i).identity,fun _ => rfl⟩
    · rw [away i hi,Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
  choose M P eq a mark support using ex
  exact ⟨M,P,funext eq,a,mark,support⟩

variable (test : Tests E f)
include test in
theorem laws : TraceLaws (alphabet E) R.x R.y := by
  refine ⟨R.normalized,fun A ok => ?_⟩
  obtain ⟨M,P,rfl,a,mark,_⟩ := supported_lift E (s := Finset.univ) ok (by simp)
  exact R.specialize a (test P mark)

variable {G : ∀ i,Op (D i)} (right : ∀ i,C i * G i = 1)

include right in
theorem full (h : Ready f) (pd : (reduced f (view D s)).PosDef) :
    (laws E R test).Rigid s := by
  intro A ok away nz
  obtain ⟨M,P,rfl,a,mark,supp⟩ := supported_lift E ok away
  have live := R.mixed a nz
  intro i
  apply scalar_down (right i) (a i)
  apply (E i).scalar_or_trace (mark i)
  intro zero
  by_cases hi : i ∈ s
  · apply live
    apply vanish_full f P h pd supp ⟨⟨i,hi⟩,zero⟩
    rw [dual_of_ready h]
    exact test P mark
  rw [supp i hi,Matrix.trace_one] at zero
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero zero

include right in
theorem split (h : Ready f) (out : j ∉ s) (dim : 1 < h.ranks.dim j)
    (ind : h.ranks.independent j s) : (laws E R test).Independent j s := by
  intro A ok away nz
  obtain ⟨M,P,rfl,a,mark,supp⟩ := supported_lift E ok away
  apply scalar_down (right j) (a j)
  apply (E j).scalar_or_trace (mark j)
  intro zero
  apply R.mixed a nz
  apply vanish_independent f P h out dim ind supp zero
  rw [dual_of_ready h]
  apply test
  intro i
  by_cases hi : i ∈ ({j} : Finset I)
  · rw [select,ite_eq_left hi]
    exact mark i
  rw [select,ite_eq_right hi]
  exact (E i).identity

end IntrinsicRow

end Holant.Pauli.Change
