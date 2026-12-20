import Holant.MachineJointMatrixUnits
import Holant.MachineTerminalRankTransport
import Holant.MachineTerminalJointGauge
import Holant.MachineTerminalSimpleAlgebra

/-! Combine the numerical matrix units on every slot into one system
indexed by a dependent word. The empty set has a single empty word. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.SimpleUnits
open Matrix
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [dec : ∀ i,DecidableEq (A i)]
  (U : ∀ i,A i → A i → Matrix D D K)

abbrev Word (A : I → Type) (s : Finset I) := ∀ i : {i // i ∈ s},A i.val

def split (A : I → Type) {s : Finset I} (i : I) (hi : i ∉ s) : Word A (insert i s) ≃ Word A s × A i where
  toFun x := (fun j => x ⟨j.val,Finset.mem_insert_of_mem j.property⟩,x ⟨i,Finset.mem_insert_self i s⟩)
  invFun x j :=
    if h : j.val = i then h.symm ▸ x.2
    else x.1 ⟨j.val,(Finset.mem_insert.mp j.property).resolve_left h⟩
  left_inv x := by
    funext ⟨j,hj⟩
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv x := by
    apply Prod.ext
    · funext j
      have ne : j.val ≠ i := by
        intro eq
        exact hi (eq ▸ j.property)
      simp [ne]
    · simp

/-- A single-axis matrix unit is the sum of the global matrix units
with equal spectator coordinates. -/
def axisSum (A : I → Type) [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (s : Finset I) (M : Word A s → Word A s → Matrix D D K)
    (i : {i // i ∈ s}) (a b : A i.val) : Matrix D D K :=
  ∑ x : Word A s, if x i = a then M x (Function.update x i b) else 0

structure Partial (s : Finset I) where
  units : Word A s → Word A s → Matrix D D K
  valid : SimpleUnits units
  external : ∀ i ∉ s,∀ a b x y,Commute (units x y) (U i a b)

def initial : Partial U ∅ where
  units := fun _ _ => 1
  valid := by
    let _ : Unique (Word A ∅) :=
      ⟨⟨fun i => (Finset.notMem_empty _ i.property).elim⟩,
       fun _ => funext fun i => (Finset.notMem_empty _ i.property).elim⟩
    refine ⟨?_,?_⟩
    · intro x y z t
      rw [Subsingleton.elim y z,ite_eq_left rfl,Matrix.one_mul]
    · rw [Fintype.sum_unique]
  external := by intros; exact Commute.one_left _

def Partial.extend {s : Finset I} (P : Partial U s) (i : I) (hi : i ∉ s)
    (slot : SimpleUnits (U i))
    (outside : ∀ j ∉ insert i s,∀ a b c d,Commute (U i a b) (U j c d)) :
    Partial U (insert i s) where
  units := fun x y => product P.units (U i) ((split A i hi) x) ((split A i hi) y)
  valid := (P.valid.product_units slot (fun x y a b => P.external i hi a b x y)).rename
    (split A i hi)
  external := by
    intro j hj a b x y
    have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
    exact product_commute (U j) (fun z w c d => P.external j hjs c d z w)
      (outside j hj) _ _ a b

omit [Fintype I] in
theorem Partial.extend_new_axis {s : Finset I} (P : Partial U s) (i : I) (hi : i ∉ s)
    (slot : SimpleUnits (U i))
    (outside : ∀ j ∉ insert i s,∀ a b c d,Commute (U i a b) (U j c d))
    (a b : A i) :
    axisSum A (insert i s) (P.extend U i hi slot outside).units
      ⟨i,Finset.mem_insert_self i s⟩ a b = U i a b := by
  let e := split A i hi
  let k : {t // t ∈ insert i s} := ⟨i,Finset.mem_insert_self i s⟩
  have coord (z : Word A s × A i) : e.symm z k = z.2 :=
    congrArg Prod.snd (e.apply_symm_apply z)
  have update (x : Word A (insert i s)) : e (Function.update x k b) = ((e x).1,b) := by
    apply Prod.ext
    · funext t
      let t' : {t // t ∈ insert i s} := ⟨t.val,Finset.mem_insert_of_mem t.property⟩
      have ne : t' ≠ k := by
        intro eq
        have ht : t.val = i := congrArg Subtype.val eq
        exact hi (ht ▸ t.property)
      exact Function.update_of_ne ne b x
    · exact Function.update_self k b x
  unfold axisSum
  rw [← e.symm.sum_comp]
  change (∑ z : Word A s × A i, if e.symm z k = a then
    product P.units (U i) (e (e.symm z)) (e (Function.update (e.symm z) k b)) else 0) = _
  simp only [coord,update,Equiv.apply_symm_apply]
  exact product_right_axis P.valid a b

omit [Fintype I] in
theorem Partial.extend_old_axis {s : Finset I} (P : Partial U s) (i : I) (hi : i ∉ s)
    (slot : SimpleUnits (U i))
    (outside : ∀ j ∉ insert i s,∀ a b c d,Commute (U i a b) (U j c d))
    (j : {j // j ∈ s}) (a b : A j.val) :
    axisSum A (insert i s) (P.extend U i hi slot outside).units
      ⟨j.val,Finset.mem_insert_of_mem j.property⟩ a b = axisSum A s P.units j a b := by
  let e := split A i hi
  let old (t : {t // t ∈ s}) : {t // t ∈ insert i s} :=
    ⟨t.val,Finset.mem_insert_of_mem t.property⟩
  let k : {t // t ∈ insert i s} := ⟨i,Finset.mem_insert_self i s⟩
  have coord (z : Word A s × A i) : e.symm z (old j) = z.1 j :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply z)) j
  have update (x : Word A (insert i s)) :
      e (Function.update x (old j) b) = (Function.update (e x).1 j b,(e x).2) := by
    apply Prod.ext
    · funext t
      change Function.update x (old j) b (old t) = Function.update (e x).1 j b t
      by_cases eq : t = j
      · subst t
        rw [Function.update_self,Function.update_self]
      · have ne : old t ≠ old j := by
          intro h
          have val := congrArg Subtype.val h
          exact eq (Subtype.ext val)
        rw [Function.update_of_ne ne,Function.update_of_ne eq]
        rfl
    · have ne : k ≠ old j := by
        intro eq
        have ht : j.val = i := congrArg Subtype.val eq.symm
        exact hi (ht ▸ j.property)
      exact Function.update_of_ne ne b x
  unfold axisSum
  rw [← e.symm.sum_comp]
  change (∑ z : Word A s × A i,if e.symm z (old j) = a then
    product P.units (U i) (e (e.symm z)) (e (Function.update (e.symm z) (old j) b)) else 0) = _
  simp only [coord,update,Equiv.apply_symm_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x j = a
  · simp only [h,ite_true,product,← Matrix.mul_sum,slot.one,Matrix.mul_one]
  · simp [h]

def Partial.Recovers {s : Finset I} (P : Partial U s) : Prop :=
  ∀ i : {i // i ∈ s},∀ a b,axisSum A s P.units i a b = U i.val a b

omit [Fintype I] in
theorem initial_recovers : (initial U).Recovers U := by
  rintro ⟨i,h⟩
  exact (Finset.notMem_empty i h).elim

omit [Fintype I] in
theorem Partial.extend_recovers {s : Finset I} (P : Partial U s) (i : I) (hi : i ∉ s)
    (slot : SimpleUnits (U i))
    (outside : ∀ j ∉ insert i s,∀ a b c d,Commute (U i a b) (U j c d))
    (old : P.Recovers U) : (P.extend U i hi slot outside).Recovers U := by
  rintro ⟨j,hj⟩ a b
  rcases Finset.mem_insert.mp hj with eq | member
  · subst j
    exact P.extend_new_axis U i hi slot outside a b
  · exact (P.extend_old_axis U i hi slot outside ⟨j,member⟩ a b).trans (old ⟨j,member⟩ a b)

theorem all_units (slots : ∀ i,SimpleUnits (U i))
    (commutes : ∀ i j,i ≠ j → ∀ a b c d,Commute (U i a b) (U j c d)) :
    Nonempty (Partial U Finset.univ) := by
  have build (s : Finset I) : Nonempty (Partial U s) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨initial U⟩
    | @insert i s hi ih =>
      obtain ⟨P⟩ := ih
      refine ⟨P.extend U i hi (slots i) ?_⟩
      intro j hj a b c d
      exact commutes i j (fun eq => hj (eq ▸ Finset.mem_insert_self i s)) a b c d
  exact build Finset.univ

theorem all_units_with_axes (slots : ∀ i,SimpleUnits (U i))
    (commutes : ∀ i j,i ≠ j → ∀ a b c d,Commute (U i a b) (U j c d)) :
    ∃ P : Partial U Finset.univ,P.Recovers U := by
  have build (s : Finset I) : ∃ P : Partial U s,P.Recovers U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨initial U,initial_recovers U⟩
    | @insert i s hi ih =>
      obtain ⟨P,hP⟩ := ih
      have outside : ∀ j ∉ insert i s,∀ a b c d,Commute (U i a b) (U j c d) := by
        intro j hj a b c d
        exact commutes i j (fun eq => hj (eq ▸ Finset.mem_insert_self i s)) a b c d
      exact ⟨P.extend U i hi (slots i) outside,P.extend_recovers U i hi (slots i) outside hP⟩
  exact build Finset.univ

/-- A full-size system of matrix units supplies a reciprocal frame
without an extra spectator coordinate. -/
theorem full_frame {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Nonempty D]
    (M : W → W → Matrix D D K) (units : SimpleUnits M)
    (full : Fintype.card W = Fintype.card D)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ (E : Matrix D W K) (F : Matrix W D K), E * F = 1 ∧ F * E = 1 ∧
      ∀ a b,F * M a b * E = Matrix.single a b 1 := by
  let w : W := Classical.choice inferInstance
  obtain ⟨m,pieces⟩ := units.pieces_of_units w characteristic
  obtain ⟨E,F,frame⟩ := pieces.tensor_frame () w
  have block : Pieces.block (fun _ : Unit => M) () = (1 : Matrix D D K) := units.one
  rw [block] at frame
  have size := rank_of_paired_frame frame.project frame.inverse
  rw [Matrix.rank_one,Fintype.card_prod,Fintype.card_fin,← full] at size
  have r : (M w w).rank = 1 := by
    have pos : 0 < Fintype.card W := Fintype.card_pos
    have h : Fintype.card W * (M w w).rank = Fintype.card W * 1 := by simpa using size.symm
    exact Nat.eq_of_mul_eq_mul_left pos h
  let coord : W ≃ W × Fin (M w w).rank :=
    { toFun := fun x => (x,⟨0,by omega⟩)
      invFun := fun z => z.1
      left_inv := fun _ => rfl
      right_inv := by
        intro z
        refine Prod.ext rfl ?_
        apply Fin.ext
        have := z.2.isLt
        dsimp only
        omega }
  refine ⟨E.submatrix id coord,F.submatrix coord id,?_ ,?_ ,?_⟩
  · rw [← Matrix.submatrix_mul _ _ _ _ _ coord.bijective,frame.project,Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,frame.inverse,
      Matrix.submatrix_one_equiv]
  · intro a b
    have eq := congrArg (fun T => Matrix.submatrix T coord coord) (frame.slice (a,b))
    dsimp only at eq
    rw [Matrix.submatrix_mul _ _ coord id coord Function.bijective_id,
      Matrix.submatrix_mul _ _ coord id id Function.bijective_id,Matrix.submatrix_id_id] at eq
    rw [eq]
    ext x y
    rw [Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply]
    simp [coord,Matrix.single_apply]

omit [Fintype I] [DecidableEq D] in
/-- In the combined frame every recovered axis is the corresponding
single-slot matrix algebra. -/
theorem frame_axis {s : Finset I} (M : Word A s → Word A s → Matrix D D K)
    (E : Matrix D (Word A s) K) (F : Matrix (Word A s) D K)
    (frame : ∀ x y,F * M x y * E = Matrix.single x y 1)
    (i : {i // i ∈ s}) (a b : A i.val) :
    F * axisSum A s M i a b * E =
      JointFrame.slotMatrix i (Matrix.single a b 1) := by
  have hd : dec = fun i (a b : A i) => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  unfold axisSum
  rw [Matrix.mul_sum,Matrix.sum_mul]
  have apply_frame (z : Word A s) :
      F * (if z i = a then M z (Function.update z i b) else 0) * E =
        if z i = a then Matrix.single z (Function.update z i b) 1 else 0 := by
    split
    · exact frame _ _
    · rw [Matrix.mul_zero,Matrix.zero_mul]
  simp_rw [apply_frame]
  ext x y
  rw [Matrix.sum_apply,Fintype.sum_eq_single x]
  · let e := Equiv.piSplitAt i (fun j : {t // t ∈ s} => A j.val)
    have rest : (e (Function.update x i b)).2 = (e x).2 := by
      funext j
      exact Function.update_of_ne j.property b x
    have val : (e (Function.update x i b)).1 = b := Function.update_self _ _ _
    have test : Function.update x i b = y ↔ b = y i ∧ (e x).2 = (e y).2 := by
      rw [← e.injective.eq_iff,Prod.ext_iff,val,rest]
      rfl
    rw [JointFrame.slotMatrix,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.single_apply,
      Matrix.one_apply]
    simp only [Matrix.ite_apply,Matrix.zero_apply,Matrix.single_apply]
    have first : (e x).1 = x i := rfl
    have second : (e y).1 = y i := rfl
    split_ifs <;> grind
  · intro z ne
    simp [Matrix.ite_apply,ne]

omit [Fintype I] in
theorem frame_recovers_axis {s : Finset I} (P : Partial U s) (recover : P.Recovers U)
    (E : Matrix D (Word A s) K) (F : Matrix (Word A s) D K)
    (frame : ∀ x y,F * P.units x y * E = Matrix.single x y 1)
    (i : {i // i ∈ s}) (a b : A i.val) :
    F * U i.val a b * E = JointFrame.slotMatrix i (Matrix.single a b 1) := by
  rw [← recover i a b]
  exact frame_axis P.units E F frame i a b

end Holant.Oracle.Chart.SimpleUnits
