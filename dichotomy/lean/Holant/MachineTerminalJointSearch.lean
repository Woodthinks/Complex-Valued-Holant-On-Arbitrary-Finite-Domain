import Holant.MachineTerminalJointSystem

/-! Joint recovery on the terminal page. The polynomial system uses the
sector projector and *all* of its slot projectors. Its witness is a
single pair of rectangular matrices in a fixed-degree extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical Kronecker

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {A : I → Type} [∀ i,Fintype (A i)]
  {K L : Type} [Field K] [Field L] {d : ℕ}

omit [Fintype I] [∀ i,Fintype (A i)] in
theorem slot_embedding_map (φ : K →+* L) (i : I) :
    (slotEmbedding (A:=A) i).map φ = slotEmbedding i := by
  ext ⟨x,y⟩ a
  let p := (x i,y i) = a ∧ (fun j : {j // j ≠ i} => x j.val) = (fun j : {j // j ≠ i} => y j.val)
  change φ (if p then 1 else 0) = if p then 1 else 0
  split <;> simp

theorem canonical_map (φ : K →+* L) (i : I) :
    (canonicalSlot (A:=A) i).map φ = canonicalSlot i := by
  have e := slot_embedding_map (A:=A) φ i
  have h (a b) := congrArg (fun M => M a b) e
  ext a b
  simp only [Matrix.map_apply] at h
  simp only [canonicalSlot,slotReadback,Matrix.map_apply,Matrix.mul_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.transpose_apply,map_sum,map_mul,map_inv₀,map_natCast,h]

theorem shape_map (φ : K →+* L) (s : Shape I d) (i : I) :
    (shapeSlot s i).map φ = shapeSlot s i := by
  unfold shapeSlot
  split
  · ext; simp
  exact canonical_map φ i

variable {X : Type} {enc : X → Oracle.Word}
  {J Ω R : X → Type} [∀ x,Field (J x)] [∀ x,Field (Ω x)] [∀ x,Field (R x)]
  [∀ x,Algebra (J x) (Ω x)] [∀ x,Algebra (J x) (R x)] [∀ x,Fintype (R x)]
  {e : Index J} {f : Index R} {n : ℕ} {P : ∀ x,Matrix D D (J x)}
  {Q : ∀ x,I → Matrix (D × D) (D × D) (J x)}

theorem shape_read (ops : e.RingOps false (fun _ => True) enc)
    (s : Shape I d) (i : I) :
    MatRead enc e (fun x => shapeSlot (R:=J x) s i) := by
  by_cases h : (s i).val = 0
  · simpa only [shapeSlot,ite_eq_left h] using MatRead.zero ops (ShapeWord s × ShapeWord s)
      (ShapeWord s × ShapeWord s)
  simpa only [shapeSlot,ite_eq_right h] using canonical_slot_read (A:=ShapeLetter s) ops i

theorem recover_shape (s : Shape I d)
    (hs : (shapeSystem (D:=D) s).Sufficient J Ω n)
    (ext : Extension.Indexed enc e f) (degree : ∀ x,n ∣ Module.finrank (J x) (R x))
    (hp : MatRead enc e P) (hq : ∀ i,MatRead enc e (fun x => Q x i))
    (existsChart : ∀ x,∃ U V,Fits ((P x).map (algebraMap (J x) (Ω x)))
      (fun i => (Q x i).map (algebraMap (J x) (Ω x))) (shapeSlot s) U V) :
    ∃ (U : ∀ x,Matrix D (ShapeWord s) (R x)) (V : ∀ x,Matrix (ShapeWord s) D (R x)),
      MatRead enc f U ∧ MatRead enc f V ∧ ∀ x,
        Fits ((P x).map (algebraMap (J x) (R x))) (fun i => (Q x i).map (algebraMap (J x) (R x)))
          (shapeSlot s) (U x) (V x) := by
  let a := fun x => coefficients (P x) (Q x) (shapeSlot s)
  have read : Read enc e a := by
    rintro (⟨i,j⟩|⟨t,i,j⟩|⟨t,i,j⟩)
    · exact hp i j
    · exact hq t i j
    · exact shape_read ext.ground s t i j
  have solv (x) : ∃ z,(shapeSystem (D:=D) s).Holds (algebraMap (J x) (Ω x) ∘ a x) z := by
    obtain ⟨U,V,h⟩ := existsChart x
    refine ⟨entries U V,?_⟩
    simp only [a,coefficients_map,shape_map,shapeSystem]
    exact h.holds
  obtain ⟨z,hz,eq⟩ := hs.select ext degree read solv
  refine ⟨fun x => leftMatrix (z x),fun x => rightMatrix (z x),
    fun i j => hz (.inl (i,j)),fun i j => hz (.inr (i,j)),fun x => ?_⟩
  have h := eq x
  simp only [a,coefficients_map,shape_map,shapeSystem] at h
  exact (holds_iff _).mp h

end Holant.Oracle.Chart.JointFrame
