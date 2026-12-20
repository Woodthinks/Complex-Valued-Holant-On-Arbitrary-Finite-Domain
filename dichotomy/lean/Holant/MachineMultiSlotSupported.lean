import Holant.MachineMultiSlotUnits
import Holant.MachineTerminalCasimirStandard
import Holant.MachineTerminalJointQuery
import Holant.MachineTerminalProjectedAlgebra
import Holant.MachineTerminalStandardAlgebra

/-! Turn the common matrix-unit frame into the exact joint slot
projectors consumed by the bounded terminal search. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix SimpleUnits Transfer.Along
open scoped Classical Kronecker

variable {D W A K : Type} [Fintype D] [Fintype W] [Fintype A]
  [DecidableEq D] [DecidableEq W] [DecidableEq A] [Field K]

omit [DecidableEq D] [DecidableEq A] [Fintype D] in
private theorem normalized_flat (U : A → A → Matrix D D K) (m : ℕ) :
    flattenProjection (Pieces.normalized (fun _ : Unit => U) (fun _ => m)) =
      (m : K)⁻¹ • (∑ a, ∑ b, Matrix.vecMulVec (Weyl.flat (U a b)) (Weyl.flat (U b a)ᵀ)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [flattenProjection,Pieces.normalized,Fintype.sum_unique,Pieces.part,Matrix.smul_apply,
    Matrix.sum_apply,Matrix.kronecker_apply,Matrix.vecMulVec_apply,Weyl.flat,Matrix.transpose_apply]

omit [Fintype D] [DecidableEq D] [DecidableEq W] [DecidableEq A] in
theorem normalized_conjugation (E : Matrix D W K) (F : Matrix W D K)
    (U : A → A → Matrix W W K) (m : ℕ) :
    flattenProjection (Pieces.normalized (fun _ : Unit => fun a b => E * U a b * F) (fun _ => m)) =
      stack E F * flattenProjection (Pieces.normalized (fun _ : Unit => U) (fun _ => m)) * stack F E := by
  have dual : (stack F E)ᵀ = stack Fᵀ Eᵀ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rfl
  rw [normalized_flat,normalized_flat,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose,dual,← flat_stack,Matrix.transpose_mul,Matrix.mul_assoc]

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i,Fintype (T i)] [decT : ∀ i,DecidableEq (T i)] [∀ i,Nonempty (T i)]

omit [DecidableEq D] [Fintype I] [DecidableEq I] in
/-- Expand a joint frame on the active corner back to the full
physical alphabet. -/
theorem Fits.expand_corner {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {P : Matrix D D K} {R : I → Matrix (D × D) (D × D) K}
    {Q : I → Matrix (B × B) (B × B) K} {S : I → Matrix (C × C) (C × C) K}
    (U : Matrix D B K) (V : Matrix B D K) (uv : U * V = P) (vu : V * U = 1)
    (supported : ∀ i,R i = stack U V * Q i * stack V U)
    {E : Matrix B C K} {F : Matrix C B K} (fit : Fits 1 Q S E F) :
    Fits P R S (U * E) (F * V) := by
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [Matrix.mul_assoc U E,← Matrix.mul_assoc E F V,fit.project,Matrix.one_mul,uv]
  · rw [Matrix.mul_assoc F V,← Matrix.mul_assoc V U E,vu,Matrix.one_mul,fit.inverse]
  · rw [supported i,fit.slots i,← stack_mul,← stack_mul]
    simp only [Matrix.mul_assoc]

/-- Changing the outer physical wire gauge keeps the compressed slot
projector exactly the same. -/
theorem gauge_compressed {B : Type} [Fintype B]
    (G H : Matrix D D K) (_gh : G * H = 1) (hg : H * G = 1)
    (U : Matrix D B K) (V : Matrix B D K) (Q : Matrix (D × D) (D × D) K) :
    stack (V * H) (G * U) * (stack G H * Q * stack H G) * stack (G * U) (V * H) =
      stack V U * Q * stack U V := by
  rw [show stack (V * H) (G * U) = stack V U * stack H G by rw [stack_mul],
    show stack (G * U) (V * H) = stack G H * stack U V by rw [stack_mul]]
  have inverse : stack H G * stack G H = 1 := by rw [stack_mul,hg,stack_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stack H G) (stack G H),inverse,Matrix.one_mul,
    ← Matrix.mul_assoc (stack H G) (stack G H),inverse,Matrix.one_mul]

theorem gauge_frame {B : Type} [Fintype B] [DecidableEq B]
    (G H : Matrix D D K) (hg : H * G = 1)
    (U : Matrix D B K) (V : Matrix B D K) {P : Matrix D D K}
    (uv : U * V = P) (vu : V * U = 1) :
    (G * U) * (V * H) = G * P * H ∧ (V * H) * (G * U) = 1 := by
  constructor
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U V H,uv]
  · rw [Matrix.mul_assoc V H,← Matrix.mul_assoc H G U,hg,Matrix.one_mul,vu]

theorem Supported.conjugate {d : ℕ}
    {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K} {s : Shape I d}
    (h : Supported d K P Q s) (G H : Matrix D D K) (_gh : G * H = 1) (hg : H * G = 1) :
    Supported d K (G * P * H) (fun i => stack G H * Q i * stack H G) s := by
  obtain ⟨E,F,fit⟩ := h
  refine ⟨G * E,F * H,?_,?_,fun i => ?_⟩
  · simpa only [Matrix.mul_assoc,fit.project] using (gauge_frame G H hg E F fit.project fit.inverse).1
  · exact (gauge_frame G H hg E F fit.project fit.inverse).2
  · rw [fit.slots i,← stack_mul,← stack_mul]
    simp only [Matrix.mul_assoc]

omit [DecidableEq D] in
/-- A supported shape on the active corner yields the same shape in
the original physical coordinates. -/
theorem Supported.expand_corner {B : Type} [Fintype B] [DecidableEq B] {d : ℕ}
    (P : Matrix D D K) (R : I → Matrix (D × D) (D × D) K)
    (Q : I → Matrix (B × B) (B × B) K) (s : Shape I d)
    (U : Matrix D B K) (V : Matrix B D K) (uv : U * V = P) (vu : V * U = 1)
    (supported : ∀ i,R i = stack U V * Q i * stack V U)
    (h : Supported d K 1 Q s) : Supported d K P R s := by
  obtain ⟨E,F,fit⟩ := h
  exact ⟨U * E,F * V,fit.expand_corner U V uv vu supported⟩

omit [∀ i,Nonempty (T i)] in
theorem full_frame_fits (U : ∀ i,T i → T i → Matrix D D K)
    (M : (∀ i,T i) → (∀ i,T i) → Matrix D D K)
    (E : Matrix D (∀ i,T i) K) (F : Matrix (∀ i,T i) D K)
    (ef : E * F = 1) (fe : F * E = 1)
    (frame : ∀ x y,F * M x y * E = Matrix.single x y 1)
    (axis : ∀ i a b,U i a b = ∑ x : (∀ i,T i),
      if x i = a then M x (Function.update x i b) else 0)
    (Q : I → Matrix (D × D) (D × D) K)
    (read : ∀ i,Q i = flattenProjection (Pieces.normalized (fun _ : Unit => U i)
      (fun _ => Fintype.card (Rest T i)))) :
    Fits 1 Q canonicalSlot E F := by
  have hd : decT = fun i (a b : T i) => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst decT
  refine ⟨ef,fe,fun i => ?_⟩
  have native (a b : T i) : U i a b = E * slotMatrix i (Matrix.single a b (1 : K)) * F := by
    have eq : F * U i a b * E = slotMatrix i (Matrix.single a b 1) := by
      rw [axis,Matrix.mul_sum,Matrix.sum_mul]
      have apply_frame (z : Word T) :
          F * (if z i = a then M z (Function.update z i b) else 0) * E =
            if z i = a then Matrix.single z (Function.update z i b) 1 else 0 := by
        split
        · exact frame _ _
        · rw [Matrix.mul_zero,Matrix.zero_mul]
      simp_rw [apply_frame]
      ext x y
      rw [Matrix.sum_apply,Fintype.sum_eq_single x]
      · let e := Equiv.piSplitAt i T
        have rest : (e (Function.update x i b)).2 = (e x).2 := by
          funext j
          exact Function.update_of_ne j.property b x
        have val : (e (Function.update x i b)).1 = b := Function.update_self _ _ _
        have test : Function.update x i b = y ↔ b = y i ∧ (e x).2 = (e y).2 := by
          rw [← e.injective.eq_iff,Prod.ext_iff,val,rest]
          rfl
        rw [slotMatrix,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.single_apply,
          Matrix.one_apply]
        simp only [Matrix.ite_apply,Matrix.zero_apply,Matrix.single_apply]
        have first : (e x).1 = x i := rfl
        have second : (e y).1 = y i := rfl
        split_ifs <;> grind
      · intro z ne
        simp [Matrix.ite_apply,ne]
    calc
      _ = (E * F) * U i a b * (E * F) := by rw [ef,Matrix.one_mul,Matrix.mul_one]
      _ = E * (F * U i a b * E) * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [eq]
  rw [read i,canonicalSlot_normalized]
  simpa only [← native] using normalized_conjugation E F
    (fun a b : T i => slotMatrix i (Matrix.single a b (1 : K))) (Fintype.card (Rest T i))

/-- Padding is recorded by zero slot projectors while its coordinate
has dimension one. -/
theorem full_frame_supported {d : ℕ} (s : Shape I d)
    (U : ∀ i,ShapeLetter s i → ShapeLetter s i → Matrix D D K)
    (M : ShapeWord s → ShapeWord s → Matrix D D K)
    (E : Matrix D (ShapeWord s) K) (F : Matrix (ShapeWord s) D K)
    (ef : E * F = 1) (fe : F * E = 1)
    (frame : ∀ x y,F * M x y * E = Matrix.single x y 1)
    (axis : ∀ i a b,U i a b = ∑ x : ShapeWord s,
      if x i = a then M x (Function.update x i b) else 0)
    (Q : I → Matrix (D × D) (D × D) K)
    (read : ∀ i,Q i = if (s i).val = 0 then 0 else
      flattenProjection (Pieces.normalized (fun _ : Unit => U i)
        (fun _ => Fintype.card (Rest (ShapeLetter s) i)))) :
    Supported d K 1 Q s := by
  let _ : ∀ i,Nonempty (ShapeLetter s i) := fun i => ⟨⟨0,by simp⟩⟩
  let Q' (i : I) : Matrix (D × D) (D × D) K := flattenProjection (Pieces.normalized (fun _ : Unit => U i)
    (fun _ => Fintype.card (Rest (ShapeLetter s) i)))
  have good : Fits 1 Q' canonicalSlot E F :=
    full_frame_fits U M E F ef fe frame axis Q' (fun _ => rfl)
  refine ⟨E,F,ef,fe,fun i => ?_⟩
  by_cases zero : (s i).val = 0
  · rw [read i,ite_eq_left zero,shapeSlot,ite_eq_left zero,Matrix.mul_zero,Matrix.zero_mul]
  · rw [read i,ite_eq_right zero,shapeSlot,ite_eq_right zero]
    exact good.slots i

/-- Recover a supported joint chart from all the individual residue
matrix algebras when their dimensions fill the sector. -/
theorem supported_of_commuting_units [Nonempty D] {d : ℕ} (s : Shape I d)
    (U : ∀ i,ShapeLetter s i → ShapeLetter s i → Matrix D D K)
    (slots : ∀ i,SimpleUnits (U i))
    (commutes : ∀ i j,i ≠ j → ∀ a b c e,Commute (U i a b) (U j c e))
    (full : Fintype.card (ShapeWord s) = Fintype.card D)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0)
    (Q : I → Matrix (D × D) (D × D) K)
    (read : ∀ i,Q i = if (s i).val = 0 then 0 else
      flattenProjection (Pieces.normalized (fun _ : Unit => U i)
        (fun _ => Fintype.card (Rest (ShapeLetter s) i)))) :
    Supported d K 1 Q s := by
  let _ : Nonempty (ShapeWord s) := ⟨fun i => ⟨0,by simp⟩⟩
  obtain ⟨P,recover⟩ := SimpleUnits.all_units_with_axes U slots commutes
  let e : ShapeWord s ≃ SimpleUnits.Word (ShapeLetter s) Finset.univ :=
    { toFun := fun x j => x j.val
      invFun := fun x i => x ⟨i,Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M (x y : ShapeWord s) := P.units (e x) (e y)
  have all : SimpleUnits M := P.valid.rename e
  obtain ⟨E,F,ef,fe,frame⟩ := SimpleUnits.full_frame M all full characteristic
  have axes (i : I) (a b : ShapeLetter s i) :
      U i a b = ∑ x : ShapeWord s, if x i = a then M x (Function.update x i b) else 0 := by
    have r := recover ⟨i,Finset.mem_univ i⟩ a b
    rw [← r]
    unfold SimpleUnits.axisSum
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply congrArg (P.units (e x))
    funext ⟨j,hj⟩
    by_cases same : j = i
    · subst j
      simp [e]
    · simp [e,Subtype.ext_iff,same]
  exact full_frame_supported s U M E F ef fe frame axes Q read

/-- A common collection of residue slot algebras yields the joint
frame when the slot ranks and sector dimension match the complex
grid. Zero slots use the unique one-dimensional padded coordinate. -/
theorem supported_of_slot_algebras [Nonempty D] [IsAlgClosed K] {p d : ℕ} [CharP K p]
    (s : Shape I d) (Q : I → Matrix (D × D) (D × D) K)
    (large : Fintype.card D ^ 2 < p)
    (full : Fintype.card (ShapeWord s) = Fintype.card D)
    (corner : ∀ i,(s i).val ≠ 0 → AlgebraProjection (Q i))
    (casimir : ∀ i,(s i).val ≠ 0 →
      CasimirIdentity (Q i) 1 (Fintype.card (Rest (ShapeLetter s) i)))
    (rank : ∀ i,(s i).val ≠ 0 → (Q i).rank = (s i).val ^ 2)
    (zero : ∀ i,(s i).val = 0 → Q i = 0)
    (independent : ∀ i j,i ≠ j → ∀ a b c e,
      Commute (projectionEntry (Q i) a b) (projectionEntry (Q j) c e)) :
    Supported d K 1 Q s := by
  have characteristic (n : ℕ) (positive : 0 < n) (small : n ≤ Fintype.card D) : (n : K) ≠ 0 := by
    intro z
    have h : Fintype.card D ≤ Fintype.card D ^ 2 := by
      have pos : 0 < Fintype.card D := Fintype.card_pos
      nlinarith
    exact (small.trans_lt (h.trans_lt large)).not_ge
      (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p n).mp z))
  have dimension : (Fintype.card D : K) ≠ 0 := characteristic _ Fintype.card_pos le_rfl
  have each (i : I) (active : (s i).val ≠ 0) :
      ∃ (U : ShapeLetter s i → ShapeLetter s i → Matrix D D K),
        SimpleUnits U ∧
        (∀ a b,U a b ∈ (corner i active).algebra) ∧
        Q i = flattenProjection (Pieces.normalized (fun _ : Unit => U)
          (fun _ => Fintype.card (Rest (ShapeLetter s) i))) := by
    obtain ⟨t,m,V,positive,valid,pieces,span,read⟩ :=
      (corner i active).units (casimir i active) dimension characteristic
    have size : t = (s i).val := simple_units_dimension V pieces (Q i) read (rank i active)
    let _ : Nonempty (Fin t) := ⟨⟨0,positive⟩⟩
    have bound := pieces.bounded_multiplicity
    obtain ⟨r,small,regulated,heq⟩ := bound
    have factor := simple_units_multiplicity (p:=p)
      (lt_of_le_of_lt (by nlinarith [Fintype.card_pos (α:=D)]) large) V valid regulated (small ())
    rw [Fintype.card_fin] at factor
    have shapeSize : Fintype.card (ShapeLetter s i) = t := by
      simp only [ShapeLetter,Fintype.card_fin]
      rw [max_eq_right (Nat.pos_of_ne_zero active),size]
    let e : ShapeLetter s i ≃ Fin t := Fintype.equivOfCardEq (by simpa using shapeSize)
    let U (a b : ShapeLetter s i) := V (e a) (e b)
    have word : Fintype.card (ShapeWord s) =
        Fintype.card (ShapeLetter s i) * Fintype.card (Rest (ShapeLetter s) i) := by
      simpa only [Fintype.card_prod] using Fintype.card_congr (Equiv.piSplitAt i (ShapeLetter s))
    have rest : r () = Fintype.card (Rest (ShapeLetter s) i) := by
      have pos : 0 < t := positive
      have equation : t * r () = t * Fintype.card (Rest (ShapeLetter s) i) := by
        rw [← factor,← full,word,shapeSize]
      exact Nat.eq_of_mul_eq_mul_left pos equation
    refine ⟨U,valid.rename e,?_,?_⟩
    · intro a b
      change U a b ∈ (corner i active).algebra.toSubmodule
      rw [← span]
      exact marked (P := Pieces.entries (fun _ : Unit => V)) ⟨(),e a,e b⟩
    · unfold U
      rw [← rest,normalized_rename (U := V) e (r ()),heq]
      exact read.symm
  choose V valid member representation using each
  let U (i : I) : ShapeLetter s i → ShapeLetter s i → Matrix D D K :=
    if active : (s i).val ≠ 0 then V i active else fun _ _ => 1
  have slots (i : I) : SimpleUnits (U i) := by
    by_cases active : (s i).val ≠ 0
    · simpa only [U,dite_eq_left active] using valid i active
    · have eq : (s i).val = 0 := not_not.mp active
      let _ : Unique (ShapeLetter s i) := by
        unfold ShapeLetter
        rw [eq]
        exact inferInstanceAs (Unique (Fin 1))
      refine ⟨?_,?_⟩
      · intro a b c e
        simp only [U,dite_eq_right active]
        rw [Subsingleton.elim b c,ite_eq_left rfl,Matrix.one_mul]
      · simp only [U,dite_eq_right active,Fintype.sum_unique]
  have commute (i j : I) (ne : i ≠ j) (a b : ShapeLetter s i) (c e : ShapeLetter s j) :
      Commute (U i a b) (U j c e) := by
    by_cases hi : (s i).val ≠ 0
    · by_cases hj : (s j).val ≠ 0
      · rw [show U i = V i hi from dite_eq_left hi,show U j = V j hj from dite_eq_left hj]
        exact span_entries_commute (Q i) (Q j) (independent i j ne) _ _
          ((corner i hi).fixed_in_entry_span _ (member i hi a b))
          ((corner j hj).fixed_in_entry_span _ (member j hj c e))
      · simp only [U,dite_eq_right hj,Commute.one_right]
    · simp only [U,dite_eq_right hi,Commute.one_left]
  apply supported_of_commuting_units s U slots commute full characteristic Q
  intro i
  by_cases hi : (s i).val = 0
  · rw [ite_eq_left hi,zero i hi]
  · rw [ite_eq_right hi]
    simpa only [U,dite_eq_left hi] using representation i hi

omit [DecidableEq D] in
/-- Run the finite-slot construction in a chosen active corner,
then transport its supported chart back to the ambient matrices. -/
theorem supported_of_corner_algebras {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [IsAlgClosed K] {p d : ℕ} [CharP K p]
    (P : Matrix D D K) (R : I → Matrix (D × D) (D × D) K) (s : Shape I d)
    (E : Matrix D B K) (F : Matrix B D K) (ef : E * F = P) (fe : F * E = 1)
    (support : ∀ i,R i = stack E F * (stack F E * R i * stack E F) * stack F E)
    (large : Fintype.card B ^ 2 < p) (full : Fintype.card (ShapeWord s) = Fintype.card B)
    (corner : ∀ i,(s i).val ≠ 0 → AlgebraProjection (stack F E * R i * stack E F))
    (casimir : ∀ i,(s i).val ≠ 0 →
      CasimirIdentity (stack F E * R i * stack E F) 1 (Fintype.card (Rest (ShapeLetter s) i)))
    (rank : ∀ i,(s i).val ≠ 0 →
      (stack F E * R i * stack E F).rank = (s i).val ^ 2)
    (zero : ∀ i,(s i).val = 0 → stack F E * R i * stack E F = 0)
    (independent : ∀ i j,i ≠ j → ∀ a b c e,
      Commute (projectionEntry (stack F E * R i * stack E F) a b)
        (projectionEntry (stack F E * R j * stack E F) c e)) :
    Supported d K P R s := by
  have h := supported_of_slot_algebras s (fun i => stack F E * R i * stack E F)
    large full corner casimir rank zero independent
  exact h.expand_corner P R _ s E F ef fe support

/-- Construct the joint frame from commuting slot projectors directly
on an idempotent sector. -/
theorem supported_of_sector_projectors [Nonempty D] [IsAlgClosed K] {p d : ℕ} [CharP K p]
    (P : Matrix D D K) (R : I → Matrix (D × D) (D × D) K) (s : Shape I d)
    (idem : P * P = P) (_live : P ≠ 0)
    (large : Fintype.card D ^ 2 < p)
    (full : Fintype.card (ShapeWord s) = P.rank)
    (corner : ∀ i,(s i).val ≠ 0 → CornerProjection (R i) P)
    (casimir : ∀ i,(s i).val ≠ 0 →
      CasimirIdentity (R i) P (Fintype.card (Rest (ShapeLetter s) i)))
    (rank : ∀ i,(s i).val ≠ 0 → (R i).rank = (s i).val ^ 2)
    (zero : ∀ i,(s i).val = 0 → R i = 0)
    (independent : ∀ i j,i ≠ j → ∀ a b c e,
      Commute (projectionEntry (R i) a b) (projectionEntry (R j) c e)) :
    Supported d K P R s := by
  let _ : Nonempty (ShapeWord s) := ⟨fun i => ⟨0,by simp⟩⟩
  have positive : 0 < P.rank := full ▸ Fintype.card_pos
  let B := Fin P.rank
  let _ : Nonempty B := ⟨⟨0,positive⟩⟩
  obtain ⟨E,F,ef,fe⟩ := idempotent_frame P idem
  have support (i : I) : R i = stack E F * (stack F E * R i * stack E F) * stack F E := by
    by_cases active : (s i).val ≠ 0
    · have h := (corner i active).matrix_support
      rw [← ef,← stack_mul] at h
      simpa only [Matrix.mul_assoc] using h.symm
    · have z : (s i).val = 0 := not_not.mp active
      rw [zero i z]
      simp
  have small : Fintype.card B ^ 2 < p := by
    have h : P.rank ≤ Fintype.card D := Matrix.rank_le_card_width P
    simpa only [B,Fintype.card_fin] using lt_of_le_of_lt (Nat.pow_le_pow_left h 2) large
  apply supported_of_corner_algebras P R s E F ef fe support small
    (by simpa [B] using full)
  · intro i hi
    exact (corner i hi).compress E F ef fe
  · intro i hi
    exact (casimir i hi).compress E F fe ef (support i)
  · intro i hi
    have h := corner_rank (R i) (stack F E * R i * stack E F)
      (stack E F) (stack F E) rfl (support i).symm
    rw [← h,rank i hi]
  · intro i hi
    rw [zero i hi]
    simp
  · intro i j ne a b c e
    by_cases hi : (s i).val = 0
    · rw [zero i hi]
      rw [Matrix.mul_zero,Matrix.zero_mul]
      exact Commute.zero_left _
    by_cases hj : (s j).val = 0
    · rw [zero j hj]
      rw [Matrix.mul_zero,Matrix.zero_mul]
      exact Commute.zero_right _
    exact (corner i hi).compress_commute (corner j hj) E F ef (independent i j ne) a b c e
end Holant.Oracle.Chart.JointFrame
