import Holant.MachineTerminalJointGauge

/-! The canonical observable of a slot is the normalized trace over its
spectators, followed by insertion of the identity on those spectators. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i, Fintype (A i)]

def binaryEmbedding {B E : Type} (K : Type) [Zero K] [One K] :
    Matrix ((B × E) × (B × E)) (B × B) K :=
  fun x a => if (x.1.1,x.2.1) = a ∧ x.1.2 = x.2.2 then 1 else 0

private theorem binary_gram {B E : Type} [Fintype B] [Fintype E] :
    (binaryEmbedding (B:=B) (E:=E) K)ᵀ * binaryEmbedding K =
      (Fintype.card E : K) • (1 : Matrix (B × B) (B × B) K) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul]
  let re : ((B × B) × (E × E)) ≃ ((B × E) × (B × E)) := Stack.pair
  rw [← re.sum_comp (fun x => binaryEmbedding K x a * binaryEmbedding K x b),Fintype.sum_prod_type]
  have h (c : B × B) :
      (∑ t : E × E,binaryEmbedding K (re (c,t)) a * binaryEmbedding K (re (c,t)) b) =
      if c = a ∧ c = b then (Fintype.card E : K) else 0 := by
    by_cases ha : c = a
    · by_cases hb : c = b
      · have same (t : E × E) : binaryEmbedding K (re (c,t)) a * binaryEmbedding K (re (c,t)) b =
            if t.1 = t.2 then (1 : K) else 0 := by
          by_cases eq : t.1 = t.2 <;> simp [binaryEmbedding,re,Stack.pair,ha,ha.symm.trans hb,eq]
        rw [ite_eq_left ⟨ha,hb⟩]
        simp only [same,Fintype.sum_prod_type]
        simp
      · simp [binaryEmbedding,re,Stack.pair,hb]
    · simp [binaryEmbedding,re,Stack.pair,ha]
  simp_rw [h]
  by_cases eq : a = b
  · subst b
    simp
  · have hz (c : B × B) : ¬ (c = a ∧ c = b) := fun p => eq (p.1.symm.trans p.2)
    simp [hz,eq]

def slotEmbedding (i : I) : Matrix (Word A × Word A) (A i × A i) K :=
  (binaryEmbedding K).submatrix ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i A)) id

theorem slotEmbedding_flat (i : I) (M : Matrix (A i) (A i) K) :
    slotEmbedding (A:=A) i *ᵥ flat M = flat (slotMatrix i M) := by
  funext ⟨x,y⟩
  simp only [slotEmbedding,binaryEmbedding,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.piSplitAt,Equiv.coe_fn_mk,id_eq,flat,slotMatrix,
    Matrix.kronecker_apply]
  by_cases h : (fun j : {j // j ≠ i} => x j.val) = (fun j : {j // j ≠ i} => y j.val)
  · simp [h,Matrix.one_apply]
  · simp [h]

theorem slotEmbedding_gram (i : I) :
    (slotEmbedding (A:=A) (K:=K) i)ᵀ * slotEmbedding i =
      (Fintype.card (Rest A i) : K) • (1 : Matrix (A i × A i) (A i × A i) K) := by
  unfold slotEmbedding
  rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,binary_gram]

def slotReadback (i : I) : Matrix (A i × A i) (Word A × Word A) K :=
  (Fintype.card (Rest A i) : K)⁻¹ • (slotEmbedding i)ᵀ

def canonicalSlot (i : I) : Matrix (Word A × Word A) (Word A × Word A) K :=
  slotEmbedding i * slotReadback i

theorem canonical_locus (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0) :
    SlotLocus (canonicalSlot (A:=A) (K:=K)) := by
  intro i M
  let E := slotEmbedding (A:=A) (K:=K) i
  let R := slotReadback (A:=A) (K:=K) i
  have left : R * E = 1 := by
    unfold R E
    rw [slotReadback,Matrix.smul_mul,slotEmbedding_gram,smul_smul,
      inv_mul_cancel₀ (unit i),one_smul]
  constructor
  · intro fixed
    let T : Matrix (A i) (A i) K := Matrix.of fun a b => (R *ᵥ flat M) (a,b)
    have read : flat T = R *ᵥ flat M := by funext ⟨_,_⟩; rfl
    have eq := slotEmbedding_flat i T
    rw [read,Matrix.mulVec_mulVec] at eq
    have fixed' : (E * R) *ᵥ flat M = flat M := fixed
    refine ⟨T,Matrix.ext fun x y => ?_⟩
    exact congrFun (fixed'.symm.trans eq) (x,y)
  · rintro ⟨T,rfl⟩
    change (E * R) *ᵥ flat (slotMatrix i T) = _
    rw [← slotEmbedding_flat i T,Matrix.mulVec_mulVec,Matrix.mul_assoc,left,Matrix.mul_one]

section Machine
variable {X : Type} {enc : X → Oracle.Word} {L : X → Type} [∀ x,Field (L x)]
  {e : Index L} (ops : e.RingOps false (fun _ => True) enc)

include ops in
omit [∀ i,Fintype (A i)] in
theorem slot_embedding_read (i : I) : MatRead enc e (fun x => slotEmbedding (A:=A) (K:=L x) i) := by
  intro z a
  by_cases equal : ((z.1 i,z.2 i) = a ∧
      (fun j : {j // j ≠ i} => z.1 j.val) = (fun j : {j // j ≠ i} => z.2 j.val))
  · simpa only [slotEmbedding,binaryEmbedding,Matrix.submatrix_apply,Equiv.prodCongr_apply,
      Prod.map,Equiv.piSplitAt,Equiv.coe_fn_mk,id_eq,ite_eq_left equal] using ops.one
  · simpa only [slotEmbedding,binaryEmbedding,Matrix.submatrix_apply,Equiv.prodCongr_apply,
      Prod.map,Equiv.piSplitAt,Equiv.coe_fn_mk,id_eq,ite_eq_right equal] using ops.zero

include ops in
theorem slot_readback_read (i : I) : MatRead enc e (fun x => slotReadback (A:=A) (K:=L x) i) := by
  have coefficient := ops.div ops.one (ops.nat (.const _ (Fintype.card (Rest A i))))
  exact MatRead.smul ops (slot_embedding_read (A:=A) ops i).tr
    (coefficient.cong fun _ => one_div _)

include ops in
theorem canonical_slot_read (i : I) : MatRead enc e (fun x => canonicalSlot (A:=A) (K:=L x) i) :=
  MatRead.mul ops (slot_embedding_read (A:=A) ops i) (slot_readback_read (A:=A) ops i)

end Machine
end Holant.Oracle.Chart.JointFrame
