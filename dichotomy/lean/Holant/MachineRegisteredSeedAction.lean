import Holant.MachineRegisteredSeedExpansion

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

omit [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem conjugate_kron (B : ∀ i,Matrix (D i) (D i) Ω) :
    Weyl.kron V * Weyl.kron (h.expand B) * Weyl.kron U =
      (Weyl.kron B).submatrix word.symm word.symm := by
  rw [Weyl.kron_mul,Weyl.kron_mul]
  ext z w
  obtain ⟨z,rfl⟩ := word.surjective z
  obtain ⟨w,rfl⟩ := word.surjective w
  let entry := fun k => (V k * h.expand B k * U k) (word z k) (word w k)
  have subset : (∏ k ∈ Finset.univ.map number,entry k) = ∏ k,entry k := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro k _ absent
    have extra : ∀ i,number i ≠ k := fun i eq =>
      absent (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
    have one := h.padding k extra
    unfold entry
    rw [h.expand_unused B k extra,Matrix.mul_one,(h.inverse k).2,one.elim (word z k) (word w k),
      Matrix.one_apply_eq]
  rw [Matrix.submatrix_apply,word.symm_apply_apply,word.symm_apply_apply]
  change (∏ k,entry k) = ∏ i,B i (z i) (w i)
  rw [← subset,Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold entry
  rw [h.expand_number,h.coords,h.coords]
  exact congrArg (fun Z : Matrix (D i) (D i) Ω => Z (z i) (w i)) (h.letter_left i (B i))

omit [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem commute_kron (B : ∀ i,Matrix (D i) (D i) Ω) :
    Weyl.kron (h.expand B) * Weyl.kron U =
      Weyl.kron U * (Weyl.kron B).submatrix word.symm word.symm := by
  have inv : Weyl.kron U * Weyl.kron V = 1 := by
    rw [Weyl.kron_mul]
    simp only [fun k => (h.inverse k).1,Weyl.kron_one]
  rw [← h.conjugate_kron,← Matrix.mul_assoc,← Matrix.mul_assoc,inv,Matrix.one_mul]

def recode (_h : Gauge x y free valid number letter word U V) (a : (∀ i,D i) → Ω) :=
  Weyl.kron U *ᵥ (a ∘ word.symm)

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem recode_injective : Function.Injective h.recode := by
  intro a b eq
  have inv : Weyl.kron V * Weyl.kron U = 1 := by
    rw [Weyl.kron_mul]
    simp only [fun k => (h.inverse k).2,Weyl.kron_one]
  have back := congrArg (fun q => Weyl.kron V *ᵥ q) eq
  simp only [recode,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec] at back
  exact funext fun z => by simpa only [Function.comp_apply,word.symm_apply_apply] using congrFun back (word z)

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem recode_smul (a : Ω) (z : (∀ i,D i) → Ω) : h.recode (a • z) = a • h.recode z := by
  change Weyl.kron U *ᵥ (a • (z ∘ word.symm)) = _
  exact Matrix.mulVec_smul _ _ _

omit [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem expand_action {c : Ω} (state : y = c • h.recode x)
    (B : ∀ i,Matrix (D i) (D i) Ω) :
    Weyl.kron (h.expand B) *ᵥ y = c • h.recode (Weyl.kron B *ᵥ x) := by
  have perm : (Weyl.kron B).submatrix word.symm word.symm *ᵥ (x ∘ word.symm) =
      (Weyl.kron B *ᵥ x) ∘ word.symm := by
    funext z
    exact word.symm.sum_comp (fun w => Weyl.kron B (word.symm z) w * x w)
  refine (congrArg (fun u => Weyl.kron (h.expand B) *ᵥ u) state).trans ?_
  rw [recode,Matrix.mulVec_smul,Matrix.mulVec_mulVec,h.commute_kron,
    ← Matrix.mulVec_mulVec,perm]
  rfl

omit [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem expand_eq_iff (A B : ∀ i,Matrix (D i) (D i) Ω) (a : Ω) :
    Weyl.kron (h.expand A) *ᵥ y = a • (Weyl.kron (h.expand B) *ᵥ y) ↔
      Weyl.kron A *ᵥ x = a • (Weyl.kron B *ᵥ x) := by
  obtain ⟨c,nz,state⟩ := h.shifted
  change y = c • h.recode x at state
  rw [h.expand_action state,h.expand_action state,smul_comm a c,← h.recode_smul a,
    (smul_right_injective _ nz).eq_iff,h.recode_injective.eq_iff]

end Gauge
end Holant.Oracle.Chart.Seed
