import Holant.MachineRouteJointCycle

/-! At a closed terminal cut the fitted slot splits into its native
spin and the normalized identity spectator. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame

open Matrix Weyl Chart.Transfer Oracle.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (Word A) K} {V : Matrix (Word A) D K}

private theorem slot_normalized (i : I) (T : MapOn (A i) K) :
    let r := (Equiv.piSplitAt i A).symm
    (slotEmbedding (A:=A) (K:=K) i * T * slotReadback (A:=A) (K:=K) i).submatrix (r.prodCongr r) (r.prodCongr r) =
      alongside T (ClassicalSum.Cycle.normalized (Rest A i) K) := by
  let e := Equiv.piSplitAt i A
  have entry (x y : A i × Rest A i) (z : A i × A i) :
      slotEmbedding (A:=A) (K:=K) i (e.symm x,e.symm y) z =
        if (x.1,y.1) = z ∧ x.2 = y.2 then (1 : K) else 0 := by
    let Z : Matrix (A i) (A i) K := Matrix.of fun a b => if (a,b) = z then 1 else 0
    have hz := congrFun (slotEmbedding_flat i Z) (e.symm x,e.symm y)
    simp only [Matrix.mulVec,dotProduct,Weyl.flat,slotMatrix,Matrix.submatrix_apply,
      e,Equiv.apply_symm_apply,Z,Matrix.of_apply] at hz
    by_cases h : x.2 = y.2 <;> simpa [mul_ite,e,Matrix.one_apply,h] using hz
  ext ⟨x,y⟩ ⟨a,b⟩
  change (slotEmbedding (A:=A) (K:=K) i * T * slotReadback (A:=A) (K:=K) i) (e.symm x,e.symm y) (e.symm a,e.symm b) = _
  rw [slotReadback,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  by_cases hx : x.2 = y.2 <;> by_cases ha : a.2 = b.2 <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,entry,alongside,ClassicalSum.Cycle.normalized,hx,ha,
      mul_comm,Finset.sum_ite_eq]

def splitFrame (i : I) (U : Matrix D (Word A) K) : Matrix D (A i × Rest A i) K :=
  U.submatrix id (Equiv.piSplitAt i A).symm

def splitDual (i : I) (V : Matrix (Word A) D K) : Matrix (A i × Rest A i) D K :=
  V.submatrix (Equiv.piSplitAt i A).symm id

theorem Fits.routeSlot_loop (h : Fits P Q canonicalSlot U V) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (M N : Matrix (A i) (A i) K) :
    ((h.routeSlot i unit).bridge (h.routeSlot i unit) M N) =
      embeddedMap (splitFrame i U) (splitDual i V)
        (alongside (C M N) (ClassicalSum.Cycle.normalized (Rest A i) K)) := by
  let r := (Equiv.piSplitAt i A).symm
  let H := slotEmbedding (A:=A) i * C M N * slotReadback i
  have left : (stack U V).submatrix id (r.prodCongr r) = between (splitFrame i U) (splitDual i V) := rfl
  have right : (stack V U).submatrix (r.prodCongr r) id = between (splitDual i V) (splitFrame i U) := rfl
  have eq := Matrix.submatrix_mul_equiv (stack U V * H) (stack V U)
    (Equiv.refl (D × D)) (r.prodCongr r) (Equiv.refl (D × D))
  have first := Matrix.submatrix_mul_equiv (stack U V) H
    (Equiv.refl (D × D)) (r.prodCongr r) (r.prodCongr r)
  rw [← first] at eq
  have diagonal : H.submatrix (r.prodCongr r) (r.prodCongr r) =
      alongside (C M N) (ClassicalSum.Cycle.normalized (Rest A i) K) := slot_normalized i (C M N)
  rw [diagonal] at eq
  change (stack U V * slotEmbedding (A:=A) i) * C M N * (slotReadback i * stack V U) = _
  unfold embeddedMap
  rw [← left,← right]
  exact Eq.trans (by simp only [H,Matrix.mul_assoc]; rfl) eq.symm

theorem Fits.native_closed_slot (h : Fits P Q canonicalSlot U V) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (dim : (Fintype.card (A i) : K) ≠ 0)
    (M N : Matrix (A i) (A i) K) (mn : M * N = 1) (nm : N * M = 1) :
    ∃ (f : ClosedNativeReturn
        (C ((h.routeSlot i unit).bridge (h.routeSlot i unit) M N)
          ((h.routeSlot i unit).bridge (h.routeSlot i unit) N M))),
      f.pureReturn ∧ (letI := f.spinFinite; f.M.trace = M.trace) := by
  have inverse : splitDual i V * splitFrame i U = 1 := by
    change V.submatrix (Equiv.piSplitAt i A).symm (Equiv.refl D) *
      U.submatrix (Equiv.refl D) (Equiv.piSplitAt i A).symm = 1
    rw [Matrix.submatrix_mul_equiv,h.inverse,Matrix.submatrix_one_equiv]
  have one : Support (1 : Matrix (A i) (A i) K) := ⟨Matrix.one_mul _,by rw [Matrix.trace_one]; exact dim⟩
  have pure : Pure 1 1 M N := ⟨mn,nm,Matrix.one_mul _,Matrix.one_mul _⟩
  rw [h.routeSlot_loop i unit M N,h.routeSlot_loop i unit N M,conjugation_embedded]
  exact ⟨ClosedNativeReturn.ofPure (splitFrame i U) (splitDual i V) inverse unit one pure,trivial,rfl⟩

theorem Fits.native_cycle_model (h : Fits P Q canonicalSlot U V) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (dim : (Fintype.card (A i) : K) ≠ 0)
    {n : ℕ} (P₀ : Fin (n+1) → Matrix (D × D) (D × D) K)
    (frame : ∀ j,SlotLift (P₀ j) (A i)) (M N : Fin (n+1) → Matrix (A i) (A i) K)
    (forward : ∀ j,M j * N j = 1) (backward : ∀ j,N j * M j = 1)
    (startU : (frame 0).U = (h.routeSlot i unit).U) (startV : (frame 0).V = (h.routeSlot i unit).V)
    {T : MapOn (D × D) K} (read : T = Y (P₀ 0) * (List.ofFn fun j =>
      C ((frame j).bridge (frame (finRotate _ j)) (M j) (N j))
        ((frame (finRotate _ j)).bridge (frame j) (N j) (M j))).prod) :
    ∃ f : ClosedNativeReturn T,
      f.pureReturn ∧ (letI := f.spinFinite; f.M.trace = (List.ofFn M).prod.trace) := by
  have closure := SlotLift.closed_pure_boxes_anchored P₀ frame M N
  have inv := SlotLift.prod_reciprocal (List.ofFn fun j => (M j,N j)) (by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨forward j,backward j⟩)
  simp only [List.map_ofFn] at inv
  have eq (F R : Matrix (A i) (A i) K) : (frame 0).bridge (frame 0) F R =
      (h.routeSlot i unit).bridge (h.routeSlot i unit) F R := by
    rw [SlotLift.bridge,SlotLift.bridge,startU,startV]
  dsimp only at closure
  have dec : (fun a b : D × D => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (D × D)) := Subsingleton.elim _ _
  rw [dec] at closure
  have final := read.trans closure
  rw [eq,eq] at final
  rw [final]
  exact h.native_closed_slot i unit dim _ _ inv.1 inv.2

end Holant.Oracle.Chart.JointFrame
