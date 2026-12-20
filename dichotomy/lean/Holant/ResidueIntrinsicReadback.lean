import Holant.ResidueIntrinsicRigid
import Holant.ResidueIntrinsicCriterion

/-! A left inverse for an operator at a single slot, and exclusion
of spurious witnesses on independent sets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}

variable {free : I → Prop} {L : Letters D J k free}
  {x y : (∀ i,D i) → k} (T : TraceLaws L x y)

namespace TraceLaws

theorem read_letter (full : T.Rigid {j}) (hj : free j) {A : EndAt D k j}
    {r : J j → k} (exp : A = ∑ b,r b • L.U j b) (a : J j) :
    readback y (letter j (L.V j a)) (act x j A) = r a := by
  rw [exp]
  simp only [map_sum,map_smul,T.letter_orthogonal full hj,smul_eq_mul,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem faithful (full : T.Rigid {j}) (hj : free j) : Function.Injective (act x j) := by
  intro A B eq
  obtain ⟨r,er⟩ := L.span j hj A
  obtain ⟨s,es⟩ := L.span j hj B
  have e : r = s := by
    funext a
    rw [← T.read_letter full hj er,← T.read_letter full hj es,eq]
  rw [er,es,e]

def Independent (_T : TraceLaws L x y) (j : I) (s : Finset I) : Prop :=
  ∀ A,L.Valid A → (∀ i,i ∉ insert j s → A i = 1) →
    y ⬝ᵥ (Weyl.kron A *ᵥ x) ≠ 0 → Scalar (A j)

theorem independent_zero (ind : T.Independent j s)
    (hj : free j) (hs : ∀ i ∈ s,free i) (out : j ∉ s)
    {a : J j} (ne : a ≠ L.id₀ j) (w : Choice L.id₀ s) :
    readback y (letter j (L.V j a)) (bundle L.id₀ L.U s w *ᵥ x) = 0 := by
  let B := L.BasisWord s w
  have away (i : I) (hi : i ∉ s) : B i = 1 := supply_else _ _ L.unit w i hi
  change y ⬝ᵥ (Weyl.kron (single j (L.V j a)) *ᵥ (Weyl.kron B *ᵥ x)) = 0
  rw [Matrix.mulVec_mulVec,Weyl.kron_mul]
  by_contra nz
  have z := ind _ (L.valid_mul (L.inverse_valid hj a) (L.word_valid hs w)) (by
    intro i hi
    have neq : i ≠ j := fun e => hi (Finset.mem_insert.mpr (.inl e))
    have off : i ∉ s := fun e => hi (Finset.mem_insert_of_mem e)
    rw [single_else _ neq,Matrix.one_mul]
    exact away i off) nz
  apply ne
  apply L.distinct j hj a (L.id₀ j)
  rw [L.unit]
  change Scalar (single j (L.V j a) j * B j) at z
  rwa [single_here,away j out] at z

theorem excluded (full : T.Rigid {j}) (ind : T.Independent j s)
    (hj : free j) (hs : ∀ i ∈ s,free i) (out : j ∉ s) : ¬ Seed.Admits x j s := by
  rintro ⟨A,⟨_,B,away,eq⟩,proper⟩
  obtain ⟨r,er⟩ := L.span j hj A
  obtain ⟨u,eu⟩ := word_span L.id₀ L.U L.unit (fun i hi => L.span i (hs i hi)) B away
  change Weyl.kron B = ∑ w,u w • bundle L.id₀ L.U s w at eu
  change act x j A = Weyl.kron B *ᵥ x at eq
  have zero (a : J j) (ne : a ≠ L.id₀ j) : r a = 0 := by
    rw [← T.read_letter full hj er,eq,eu,Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec,map_sum,map_smul,T.independent_zero ind hj hs out ne,
      smul_zero,Finset.sum_const_zero]
  apply proper (r (L.id₀ j))
  rw [er,Finset.sum_eq_single_of_mem (L.id₀ j) (Finset.mem_univ _),L.unit]
  intro a _ ha
  rw [zero a ha,zero_smul]

end TraceLaws

end Holant.Oracle.Chart.Intrinsic
