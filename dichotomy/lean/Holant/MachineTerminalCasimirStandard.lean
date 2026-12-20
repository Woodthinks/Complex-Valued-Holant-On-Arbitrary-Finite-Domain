import Holant.MachineTerminalCasimir
import Holant.MachineTerminalRankTransport
import Holant.MachineTerminalSimpleAlgebra

/-! The standard slot projector averages over spectator coordinates.
Its Casimir identity has integral coefficients once the square of the
spectator dimension is cleared. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {A B K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field K]

def standardProjector : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) K :=
  fun x y => if x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 ∧ x.1.2 = x.2.2 ∧ y.1.2 = y.2.2
    then (Fintype.card B : K)⁻¹ else 0

theorem standard_project (X : Matrix (A × B) (A × B) K) (a b : A × B) :
    project standardProjector X a b = if a.2 = b.2 then
      (Fintype.card B : K)⁻¹ * ∑ t : B,X (a.1,t) (b.1,t) else 0 := by
  let e : ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) := Stack.pair
  rw [project,← e.sum_comp (fun x => standardProjector (a,b) x * X x.1 x.2),
    Fintype.sum_prod_type,Fintype.sum_eq_single (a.1,b.1)]
  · by_cases h : a.2 = b.2
    · simp [e,Stack.pair,standardProjector,h,Fintype.sum_prod_type,ite_mul,Finset.mul_sum]
    · simp [e,Stack.pair,standardProjector,h]
  · intro p hp
    apply Finset.sum_eq_zero
    intro t _
    have no : ¬ (a.1 = p.1 ∧ b.1 = p.2 ∧ a.2 = b.2 ∧ t.1 = t.2) :=
      fun h => hp (Prod.ext h.1.symm h.2.1.symm)
    exact mul_eq_zero_of_left (ite_eq_right no) _

private theorem standard_casimir_entry (X : Matrix (A × B) (A × B) K) (a b u v : A × B) :
    (projectionEntry (standardProjector (K := K)) u v * X *
      projectionEntry (standardProjector (K := K)) v u) a b =
      if a.1 = u.1 ∧ b.1 = u.1 ∧ u.2 = v.2 then
        (Fintype.card B : K)⁻¹ * X (v.1,a.2) (v.1,b.2) * (Fintype.card B : K)⁻¹ else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_eq_single (v.1,b.2)]
  · rw [Matrix.mul_apply,Fintype.sum_eq_single (v.1,a.2)]
    · by_cases ha : a.1 = u.1 <;> by_cases hb : b.1 = u.1 <;> by_cases h : u.2 = v.2
      <;> simp [projectionEntry,standardProjector,ha,hb,h,eq_comm]
    · intro z hz
      have no : ¬ (a.1 = u.1 ∧ z.1 = v.1 ∧ a.2 = z.2 ∧ u.2 = v.2) :=
        fun h => hz (Prod.ext h.2.1 h.2.2.1.symm)
      exact mul_eq_zero_of_left (ite_eq_right no) _
  · intro z hz
    have no : ¬ (z.1 = v.1 ∧ b.1 = u.1 ∧ z.2 = b.2 ∧ v.2 = u.2) :=
      fun h => hz (Prod.ext h.1 h.2.2.1)
    exact mul_eq_zero_of_right _ (ite_eq_right no)

theorem standard_casimir_unit (X : Matrix (A × B) (A × B) K) (a b : A × B) :
    casimir standardProjector X a b =
      if a.1 = b.1 then (Fintype.card B : K)⁻¹ *
        ∑ i : A,X (i,a.2) (i,b.2) else 0 := by
  simp only [casimir,Matrix.sum_apply,standard_casimir_entry,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single a.1]
  · by_cases h : a.1 = b.1
    · simp only [h,true_and,ite_true,Finset.sum_ite_eq,Finset.mem_univ,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← Finset.sum_mul,← Finset.mul_sum]
      by_cases zero : (Fintype.card B : K) = 0
      · simp [zero]
      · field_simp
    · simp [h,Ne.symm h]
  · intro i hi
    simp [Ne.symm hi]

theorem standard_casimir_identity (live : (Fintype.card B : K) ≠ 0) :
    CasimirIdentity (standardProjector (A:=A) (B:=B) (K:=K)) 1 (Fintype.card B) := by
  intro X
  ext a b
  rw [Matrix.smul_apply,standard_casimir_unit]
  have tr : (project standardProjector X).trace = X.trace := by
    simp only [Matrix.trace,Matrix.diag_apply,standard_project,ite_true,Fintype.sum_prod_type,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ live,one_mul]
  rw [tr,Matrix.smul_apply,Matrix.one_apply]
  by_cases h : a = b
  · subst b
    have key : (∑ i : A,project standardProjector X (i,a.2) (i,a.2)) =
        (Fintype.card B : K)⁻¹ * X.trace := by
      simp only [standard_project,ite_true,Finset.mul_sum,Matrix.trace,Fintype.sum_prod_type,
        Matrix.diag_apply]
    rw [ite_eq_left rfl,ite_eq_left rfl,key,smul_eq_mul,smul_eq_mul,mul_one]
    field_simp
  · by_cases first : a.1 = b.1
    · have second : a.2 ≠ b.2 := fun z => h (Prod.ext first z)
      simp [standard_project,first,second,h]
    · simp [first,h]

end Holant.Oracle.Chart.JointFrame

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]

/-- In the splitting at a slot, the replayed canonical projector is
the standard spectator average. -/
theorem canonicalSlot_standard (i : I) :
    canonicalSlot (A:=A) (K:=K) i =
      (standardProjector (A:=A i) (B:=Rest A i) (K:=K)).submatrix
        ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i A))
        ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i A)) := by
  ext x y
  let e := (Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i A)
  simp only [canonicalSlot,slotReadback,Matrix.mul_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.transpose_apply,slotEmbedding,Matrix.submatrix_apply,standardProjector,
    binaryEmbedding,id_eq]
  rw [Fintype.sum_eq_single ((e x).1.1,(e x).2.1)]
  · dsimp only [e]
    split_ifs <;> grind
  · intro p hp
    have no : ¬ (((e x).1.1,(e x).2.1) = p ∧ (e x).1.2 = (e x).2.2) := fun h => hp h.1.symm
    exact mul_eq_zero_of_left (ite_eq_right no) _

theorem canonicalSlot_casimir (i : I) (live : (Fintype.card (Rest A i) : K) ≠ 0) :
    CasimirIdentity (canonicalSlot (A:=A) (K:=K) i) 1 (Fintype.card (Rest A i)) := by
  have h := (standard_casimir_identity (A:=A i) (B:=Rest A i) live).reindex (Equiv.piSplitAt i A)
  rw [← canonicalSlot_standard] at h
  simpa only [Matrix.submatrix_one_equiv] using h

theorem canonicalSlot_rank (i : I) (live : (Fintype.card (Rest A i) : K) ≠ 0) :
    (canonicalSlot (A:=A) (K:=K) i).rank = Fintype.card (A i) ^ 2 := by
  have inverse : slotReadback (A:=A) (K:=K) i * slotEmbedding (A:=A) (K:=K) i = 1 := by
    rw [slotReadback,Matrix.smul_mul,slotEmbedding_gram,smul_smul,inv_mul_cancel₀ live,one_smul]
  have eq := rank_of_paired_frame (P:=canonicalSlot (A:=A) (K:=K) i)
    (U:=slotEmbedding (A:=A) (K:=K) i) (V:=slotReadback (A:=A) (K:=K) i) rfl inverse
  simpa only [Fintype.card_prod,pow_two] using eq

/-- The canonical slot map is the trace projector of its standard
matrix units with spectator multiplicity. -/
theorem canonicalSlot_normalized (i : I) :
    canonicalSlot (A:=A) (K:=K) i =
      flattenProjection (Pieces.normalized
        (fun _ : Unit => fun a b => slotMatrix i (Matrix.single a b 1))
        (fun _ => Fintype.card (Rest A i))) := by
  rw [canonicalSlot_standard]
  ext ⟨x,y⟩ ⟨z,w⟩
  let e := Equiv.piSplitAt i A
  have slot (p q : A i) (u v : Word A) :
      slotMatrix i (Matrix.single p q (1 : K)) u v =
        if (e u).1 = p ∧ (e v).1 = q ∧ (e u).2 = (e v).2 then 1 else 0 := by
    rw [slotMatrix,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.single_apply,Matrix.one_apply]
    dsimp only [e]
    split_ifs <;> grind
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,standardProjector,
    Equiv.prodCongr_apply,Prod.map_apply,flattenProjection,Pieces.normalized,
    Fintype.sum_unique,Pieces.part,Matrix.sum_apply,smul_eq_mul,Matrix.kronecker_apply,slot]
  rw [Fintype.sum_eq_single (e x).1]
  · rw [Fintype.sum_eq_single (e y).1]
    · dsimp only [e]
      split_ifs <;> grind
    · intro b hb
      have no : ¬ ((e x).1 = (e x).1 ∧ (e y).1 = b ∧ (e x).2 = (e y).2) :=
        fun h => hb h.2.1.symm
      rw [ite_eq_right no,zero_mul]
  · intro a ha
    apply Finset.sum_eq_zero
    intro b _
    have no : ¬ ((e x).1 = a ∧ (e y).1 = b ∧ (e x).2 = (e y).2) :=
      fun h => ha h.1.symm
    rw [ite_eq_right no,zero_mul]

end Holant.Oracle.Chart.JointFrame
