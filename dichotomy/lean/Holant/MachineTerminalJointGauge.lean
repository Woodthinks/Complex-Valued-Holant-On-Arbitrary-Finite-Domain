import Holant.MachineTerminalJointFrame
import Holant.MachineFrameGauge

/-! Two joint frames of the same terminal projectors differ by a scalar
and a product of independent slot changes. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

abbrev Rest (A : I → Type) (i : I) := ∀ j : {j // j ≠ i}, A j.val
abbrev Word (A : I → Type) := ∀ i,A i

def slotMatrix (i : I) (M : Matrix (A i) (A i) K) : Matrix (Word A) (Word A) K :=
  (M ⊗ₖ (1 : Matrix (Rest A i) (Rest A i) K)).submatrix (Equiv.piSplitAt i A) (Equiv.piSplitAt i A)

def SlotLocus (C : I → Matrix (Word A × Word A) (Word A × Word A) K) : Prop :=
  ∀ i M, C i *ᵥ flat M = flat M ↔ ∃ R, M = slotMatrix i R

variable {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {C : I → Matrix (Word A × Word A) (Word A × Word A) K}
  {U U' : Matrix D (Word A) K} {V V' : Matrix (Word A) D K}

theorem Fits.slot_change (h : Fits P Q C U V) (g : Fits P Q C U' V') (locus : SlotLocus C) (i : I) :
    let e := (Equiv.piSplitAt i A).symm
    Nonempty (Frame.Product ((V' * U).submatrix e e) ((V * U').submatrix e e)) := by
  let e := (Equiv.piSplitAt i A).symm
  let emit (M : Matrix (A i) (A i) K) := U * slotMatrix i M * V
  have old (M : Matrix (A i) (A i) K) : V * emit M * U = slotMatrix i M := by
    calc
      _ = (V * U) * slotMatrix i M * (V * U) := by simp only [emit,Matrix.mul_assoc]
      _ = _ := by rw [h.inverse,Matrix.one_mul,Matrix.mul_one]
  have fits (M : Matrix (A i) (A i) K) : ∃ Z, V' * emit M * U' = slotMatrix i Z := by
    apply (locus i _).mp
    have e := h.carries_slot g i ((locus i _).mpr ⟨M,rfl⟩)
    simpa only [emit,Matrix.mul_assoc] using e
  choose W hW using fits
  have base : Frame P emit (U.submatrix id e) (V.submatrix e id) id := by
    constructor
    · rw [Matrix.submatrix_mul_equiv,h.project,Matrix.submatrix_id_id]
    · change (V * U).submatrix e e = 1
      rw [h.inverse,Matrix.submatrix_one_equiv]
    · intro M
      change (V * emit M * U).submatrix e e = _
      rw [old,slotMatrix,Matrix.submatrix_submatrix]
      simp only [e,Equiv.self_comp_symm,Matrix.submatrix_id_id,id_eq]
  have computed : Frame P emit (U'.submatrix id e) (V'.submatrix e id) W := by
    constructor
    · rw [Matrix.submatrix_mul_equiv,g.project,Matrix.submatrix_id_id]
    · change (V' * U').submatrix e e = 1
      rw [g.inverse,Matrix.submatrix_one_equiv]
    · intro M
      change (V' * emit M * U').submatrix e e = _
      rw [hW,slotMatrix,Matrix.submatrix_submatrix]
      simp only [e,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  have full : Frame.Full (id : Matrix (A i) (A i) K → Matrix (A i) (A i) K) :=
    Frame.full (by simp)
  obtain ⟨p⟩ := Frame.unique base computed full
  change Nonempty (Frame.Product (V'.submatrix e id * U.submatrix id e)
    (V.submatrix e id * U'.submatrix id e))
  exact ⟨⟨p.Z,p.X,p.L,p.Y,p.zx,p.xz,p.ly,p.yl,p.reverse,p.forward⟩⟩

private def blend (s : Finset I) (x a : Word A) : Word A :=
  fun i => if i ∈ s then x i else a i

omit [∀ i,Nonempty (A i)] in
/-- A square matrix which separates at every one-slot cut is a product of
the slot factors. Normalizing each factor at one nonzero entry gives a
single common scalar for the full chart. -/
theorem factors_of_single_cuts {S : Matrix (Word A) (Word A) K} (live : S ≠ 0)
    (cuts : ∀ i, ∃ X Z : Matrix (A i) (A i) K, X * Z = 1 ∧ Z * X = 1 ∧
      ∃ L : Matrix (Rest A i) (Rest A i) K,
        ∀ x y, S x y = X (x i) (y i) * L (fun j => x j.val) (fun j => y j.val)) :
    ∃ (s : K) (X Z : ∀ i, Matrix (A i) (A i) K), s ≠ 0 ∧
      (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧ S = s • kron X := by
  have entry : ∃ a b, S a b ≠ 0 := by
    by_contra! zero
    exact live (Matrix.ext zero)
  obtain ⟨a,b,ab⟩ := entry
  choose X Z xz zx L split using cuts
  have xab (i : I) : X i (a i) (b i) ≠ 0 := left_ne_zero_of_mul (split i a b ▸ ab)
  let X' (i : I) := (X i (a i) (b i))⁻¹ • X i
  let Z' (i : I) := (X i (a i) (b i)) • Z i
  refine ⟨S a b,X',Z',ab,?_,?_,?_⟩
  · intro i
    unfold X' Z'
    rw [Matrix.smul_mul,Matrix.mul_smul,xz,smul_smul,inv_mul_cancel₀ (xab i),one_smul]
  · intro i
    unfold X' Z'
    rw [Matrix.smul_mul,Matrix.mul_smul,zx,smul_smul,mul_inv_cancel₀ (xab i),one_smul]
  ext x y
  have partialProduct (s : Finset I) : S (blend s x a) (blend s y b) = S a b * ∏ i ∈ s, X' i (x i) (y i) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz (x a : Word A) : blend ∅ x a = a := by funext i; simp [blend]
      rw [hz,hz,Finset.prod_empty,mul_one]
    | @insert i s hi ih =>
      have sub (u v : Word A) :
          (fun j : {j // j ≠ i} => blend (insert i s) u v j.val) = fun j : {j // j ≠ i} => blend s u v j.val := by
        funext j
        simp only [blend,Finset.mem_insert,j.property,false_or]
      have old := split i (blend s x a) (blend s y b)
      have new := split i (blend (insert i s) x a) (blend (insert i s) y b)
      rw [show blend s x a i = a i from ite_eq_right hi,show blend s y b i = b i from ite_eq_right hi] at old
      rw [show blend (insert i s) x a i = x i from ite_eq_left (Finset.mem_insert_self _ _),
        show blend (insert i s) y b i = y i from ite_eq_left (Finset.mem_insert_self _ _),sub x a,sub y b] at new
      have rescale : S (blend (insert i s) x a) (blend (insert i s) y b) =
          X' i (x i) (y i) * S (blend s x a) (blend s y b) := by
        rw [new,old]
        simp only [X',Matrix.smul_apply,smul_eq_mul]
        field_simp [xab i]
      rw [rescale,ih,Finset.prod_insert hi]
      ring
  have hu (x a : Word A) : blend Finset.univ x a = x := by funext i; simp [blend]
  simpa only [hu,Matrix.smul_apply,smul_eq_mul,kron,Matrix.of_apply] using
    partialProduct Finset.univ

/-- The same product gauges have the inverse-transpose orientation at the
opposite end of the physical wire. -/
theorem Fits.product_change (h : Fits P Q C U V) (g : Fits P Q C U' V') (locus : SlotLocus C) :
    ∃ (s : K) (X Z : ∀ i, Matrix (A i) (A i) K), s ≠ 0 ∧
      (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
      V' * U = s • kron X ∧ V * U' = s⁻¹ • kron Z := by
  have live : V' * U ≠ 0 := by
    intro zero
    have eq := (h.change_inverse g).1
    rw [zero,Matrix.zero_mul] at eq
    exact zero_ne_one eq
  have cuts (i : I) : ∃ X Z : Matrix (A i) (A i) K, X * Z = 1 ∧ Z * X = 1 ∧
      ∃ L : Matrix (Rest A i) (Rest A i) K,
        ∀ x y, (V' * U) x y = X (x i) (y i) * L (fun j => x j.val) (fun j => y j.val) := by
    obtain ⟨p⟩ := h.slot_change g locus i
    refine ⟨p.X,p.Z,p.xz,p.zx,p.Y,?_⟩
    intro x y
    let e := Equiv.piSplitAt i A
    have eq := congrArg (fun M : Matrix (A i × Rest A i) (A i × Rest A i) K => M (e x) (e y)) p.forward
    simp only [Matrix.submatrix_apply,e,Equiv.symm_apply_apply] at eq
    exact eq
  obtain ⟨s,X,Z,hs,xz,zx,go⟩ := factors_of_single_cuts live cuts
  have back : (s⁻¹ • kron Z) * (V' * U) = 1 := by
    rw [go,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hs,one_smul,kron_mul]
    simp only [zx,kron_one]
  refine ⟨s,X,Z,hs,xz,zx,go,?_⟩
  calc
    _ = ((s⁻¹ • kron Z) * (V' * U)) * (V * U') := by rw [back,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,(h.change_inverse g).1,Matrix.mul_one]

end Holant.Oracle.Chart.JointFrame
