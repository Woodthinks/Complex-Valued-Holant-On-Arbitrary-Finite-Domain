import Holant.MachineTerminalCasimirStandard
import Holant.MachineTerminalProjectedAlgebra
import Holant.SharedShift

/-! The standard slot projector has a unital matrix algebra as its
fixed space and is self-adjoint for the trace pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

theorem flat_project {D : Type} [Fintype D] (Q : Matrix (D × D) (D × D) K)
    (X : Matrix D D K) : flat (project Q X) = Q *ᵥ flat X := by
  funext ⟨a,b⟩
  rfl

omit [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] in
theorem slotMatrix_one (i : I) : slotMatrix (A:=A) (K:=K) i 1 = 1 := by
  rw [slotMatrix,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

omit [∀ i,Nonempty (A i)] in
theorem slotMatrix_mul (i : I) (X Y : Matrix (A i) (A i) K) :
    slotMatrix i (X * Y) = slotMatrix i X * slotMatrix i Y := by
  rw [slotMatrix,slotMatrix,slotMatrix,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [∀ i,Fintype (A i)] in
theorem slotMatrix_kernel (i : I) (M : Matrix (A i) (A i) ℂ) :
    slotMatrix i M = Matrix.of (Pauli.Change.kernel (Pauli.Change.Bundle.one A i) M) := by
  ext x y
  rw [slotMatrix,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Matrix.of_apply,Pauli.Change.kernel]
  have e : (Equiv.piSplitAt i A x).2 = (Equiv.piSplitAt i A y).2 ↔
      ∀ j ∈ ({i} : Finset I)ᶜ, x j = y j := by
    simp only [Finset.mem_compl,Finset.mem_singleton]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h j.val j.property⟩
  by_cases h : (Equiv.piSplitAt i A x).2 = (Equiv.piSplitAt i A y).2
  · rw [ite_eq_left h,mul_one,ite_eq_left (e.mp h)]
    rfl
  · rw [ite_eq_right h,mul_zero,ite_eq_right (mt e.mpr h)]

theorem slotMatrix_commute (i j : I) (ne : i ≠ j)
    (M : Matrix (A i) (A i) ℂ) (N : Matrix (A j) (A j) ℂ) :
    Commute (slotMatrix i M) (slotMatrix j N) := by
  change slotMatrix i M * slotMatrix j N = slotMatrix j N * slotMatrix i M
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,slotMatrix_kernel,slotMatrix_kernel]
  change Pauli.Change.slot (Pauli.Change.Bundle.one A i) M
    (Pauli.Change.slot (Pauli.Change.Bundle.one A j) N f) =
      Pauli.Change.slot (Pauli.Change.Bundle.one A j) N
        (Pauli.Change.slot (Pauli.Change.Bundle.one A i) M f)
  exact Pauli.Change.slot_commute _ _ _ (by simpa [Finset.disjoint_singleton] using ne) _ _

theorem project_frame {D B : Type} [Fintype D] [Fintype B]
    (U : Matrix D B K) (V : Matrix B D K)
    (Q : Matrix (B × B) (B × B) K) (X : Matrix D D K) :
    project (stack U V * Q * stack V U) X = U * project Q (V * X * U) * V := by
  apply funext
  intro a
  apply funext
  intro b
  have e : flat (project (stack U V * Q * stack V U) X) =
      flat (U * project Q (V * X * U) * V) := by
    rw [flat_project,flat_stack,flat_project,flat_stack]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  exact congrFun e (a,b)

theorem project_in_entry_span {D : Type} [Fintype D] [DecidableEq D]
    (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) :
    project Q X ∈ Space (fun p : D × D => projectionEntry Q p.1 p.2) := by
  have eq : project Q X = ∑ p : D × D, X p.1 p.2 • projectionEntry Q p.1 p.2 := by
    ext i j
    simp only [project,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,projectionEntry]
    exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
  rw [eq]
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _ (marked (P := fun p : D × D => projectionEntry Q p.1 p.2) p)

/-- Compression of supported commuting slot images preserves their
commutation in the common corner coordinates. -/
theorem CornerProjection.compress_commute {D B : Type} [Fintype D] [Fintype B]
    [DecidableEq D] [DecidableEq B]
    {Q R : Matrix (D × D) (D × D) K} {P : Matrix D D K}
    (q : CornerProjection Q P) (r : CornerProjection R P)
    (U : Matrix D B K) (V : Matrix B D K) (uv : U * V = P)
    (independent : ∀ a b c d, Commute (projectionEntry Q a b) (projectionEntry R c d)) :
    ∀ a b c d, Commute (projectionEntry (stack V U * Q * stack U V) a b)
      (projectionEntry (stack V U * R * stack U V) c d) := by
  intro a b c d
  rw [← project_single,← project_single,project_frame,project_frame]
  let X := project Q (U * Matrix.single a b (1 : K) * V)
  let Y := project R (U * Matrix.single c d (1 : K) * V)
  have xy : Commute X Y := span_entries_commute Q R independent X Y
    (project_in_entry_span Q _) (project_in_entry_span R _)
  have sandwich (Z W : Matrix D D K) (hw : P * W = W) :
      (V * Z * U) * (V * W * U) = V * (Z * W) * U := by
    calc
      _ = V * (Z * ((U * V) * W)) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [uv,hw]
  change (V * X * U) * (V * Y * U) = (V * Y * U) * (V * X * U)
  rw [sandwich X Y (r.supported _).1,sandwich Y X (q.supported _).1,xy.eq]

section
variable {D B : Type} [Fintype D] [Fintype B] [DecidableEq B]
  (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1)

include vu in
private theorem undo_frame (X : Matrix B B K) : V * (U * X * V) * U = X := by
  calc
    _ = (V * U) * X * (V * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [vu,Matrix.one_mul,Matrix.mul_one]

include vu in
private theorem frame_product (X Y : Matrix B B K) :
    (U * X * V) * (U * Y * V) = U * (X * Y) * V := by
  calc
    _ = U * (X * ((V * U) * Y)) * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [vu,Matrix.one_mul]

include vu in
private theorem frame_trace (X : Matrix B B K) : (U * X * V).trace = X.trace := by
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,vu,Matrix.one_mul]

omit [DecidableEq B] in
private theorem frame_pairing (X : Matrix B B K) (Y : Matrix D D K) :
    (U * X * V * Y).trace = (X * (V * Y * U)).trace := by
  rw [Matrix.mul_assoc U X V,Matrix.mul_assoc U,Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

omit [DecidableEq B] in
private theorem frame_pairing_right (X : Matrix D D K) (Y : Matrix B B K) :
    (X * (U * Y * V)).trace = ((V * X * U) * Y).trace := by
  rw [Matrix.trace_mul_comm X,frame_pairing,Matrix.trace_mul_comm Y]

end

theorem AlgebraProjection.frame {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    {Q : Matrix (B × B) (B × B) K} (h : AlgebraProjection Q)
    (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1) :
    CornerProjection (stack U V * Q * stack V U) (U * V) := by
  let R := stack U V * Q * stack V U
  have read (X : Matrix D D K) : project R X = U * project Q (V * X * U) * V :=
    project_frame U V Q X
  have undo := undo_frame U V vu
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro X
    rw [read,read,undo,h.idempotent]
  · rw [read,← Matrix.mul_assoc V U V,vu,Matrix.one_mul,vu,h.unit,Matrix.mul_one]
  · intro X
    rw [read]
    constructor <;> simp only [Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc V U _,vu,Matrix.one_mul]
  · intro X Y hx hy
    have fx : project Q (V * X * U) = V * X * U := by
      rw [← undo (project Q (V * X * U)),← read,hx]
    have fy : project Q (V * Y * U) = V * Y * U := by
      rw [← undo (project Q (V * Y * U)),← read,hy]
    have xfixed : X = U * (V * X * U) * V := by rw [← fx,← read,hx]
    have yfixed : Y = U * (V * Y * U) * V := by rw [← fy,← read,hy]
    rw [xfixed,yfixed,frame_product U V vu,read,undo,h.product _ _ fx fy]
  · intro X Y
    rw [read,read,frame_pairing U V,frame_pairing_right U V X,h.trace]

theorem casimir_frame {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1)
    (Q : Matrix (B × B) (B × B) K) (X : Matrix D D K) :
    casimir (stack U V * Q * stack V U) X =
      U * casimir Q (V * X * U) * V := by
  have entry (a b : D) : projectionEntry (stack U V * Q * stack V U) a b =
      U * project Q (V * Matrix.single a b (1 : K) * U) * V := by
    rw [← project_single,project_frame]
  rw [casimir,← reciprocal_projected_casimir U V vu Q (V * X * U)]
  simp_rw [entry]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]

/-- The Casimir equation commutes with rectangular reciprocal frames. -/
theorem CasimirIdentity.frame {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1)
    {Q : Matrix (B × B) (B × B) K} {n : ℕ} (h : CasimirIdentity Q 1 n) :
    CasimirIdentity (stack U V * Q * stack V U) (U * V) n := by
  intro X
  rw [project_frame,casimir_frame U V vu,undo_frame U V vu,frame_trace U V vu]
  have eq := congrArg (fun Z : Matrix B B K => U * Z * V) (h (V * X * U))
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] using eq

theorem CasimirIdentity.compress {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    (U : Matrix D B K) (V : Matrix B D K) (vu : V * U = 1)
    {Q : Matrix (D × D) (D × D) K} {P : Matrix D D K} {n : ℕ}
    (uv : U * V = P)
    (support : Q = stack U V * (stack V U * Q * stack U V) * stack V U)
    (h : CasimirIdentity Q P n) :
    CasimirIdentity (stack V U * Q * stack U V) 1 n := by
  intro X
  have step := h (U * X * V)
  rw [support,project_frame,casimir_frame U V vu,undo_frame U V vu,undo_frame U V vu,
    frame_trace U V vu,← uv] at step
  have eq := congrArg (fun Z : Matrix D D K => V * Z * U) step
  have unit : V * (U * V) * U = 1 := by
    rw [← Matrix.mul_assoc V U V,vu,Matrix.one_mul,vu]
  simpa only [Matrix.mul_smul,Matrix.smul_mul,undo_frame U V vu,unit] using eq

theorem AlgebraProjection.conjugate {D : Type} [Fintype D] [DecidableEq D]
    {Q : Matrix (D × D) (D × D) K}
    (h : AlgebraProjection Q) (U V : Matrix D D K) (uv : U * V = 1) (vu : V * U = 1) :
    AlgebraProjection (stack U V * Q * stack V U) := by
  have g := h.frame U V vu
  rw [uv] at g
  exact ⟨g.idempotent,g.unit,g.product,g.trace⟩

theorem CornerProjection.compress {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    {Q : Matrix (D × D) (D × D) K} {P : Matrix D D K}
    (h : CornerProjection Q P) (U : Matrix D B K) (V : Matrix B D K)
    (uv : U * V = P) (vu : V * U = 1) :
    AlgebraProjection (stack V U * Q * stack U V) := by
  let R := stack V U * Q * stack U V
  have read (X : Matrix B B K) : project R X = V * project Q (U * X * V) * U :=
    project_frame V U Q X
  have restore (X : Matrix D D K) : U * (V * project Q X * U) * V = project Q X := by
    calc
      _ = (U * V) * project Q X * (U * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [uv,(h.supported X).1,(h.supported X).2]
  refine ⟨?_,?_,?_,?_⟩
  · intro X
    rw [read,read,restore,h.idempotent]
  · rw [read,Matrix.mul_one,uv,h.unit,← uv,← Matrix.mul_assoc V U V,vu,Matrix.one_mul,vu]
  · intro X Y hx hy
    have fx : project Q (U * X * V) = U * X * V := by
      rw [← restore (U * X * V),← read,hx]
    have fy : project Q (U * Y * V) = U * Y * V := by
      rw [← restore (U * Y * V),← read,hy]
    rw [read,← frame_product U V vu,h.product _ _ fx fy,frame_product U V vu,undo_frame U V vu]
  · intro X Y
    rw [read,read,frame_pairing V U,frame_pairing_right V U X,h.trace]

theorem project_trace_of_flip {D : Type} [Fintype D]
    (Q : Matrix (D × D) (D × D) K)
    (flip : ∀ x y,Q x y = Q (y.2,y.1) (x.2,x.1))
    (X Y : Matrix D D K) :
    (project Q X * Y).trace = (X * project Q Y).trace := by
  have tr (R S : Matrix D D K) :
      (R * S).trace = ∑ x : D × D,R x.1 x.2 * S x.2 x.1 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [tr,tr]
  simp only [project,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Equiv.prodComm D D).sum_comp
    (fun x => X y.1 y.2 * (Q (y.2,y.1) x * Y x.1 x.2))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [flip x y]
  cases x
  simp only [Equiv.prodComm_apply,Prod.swap_prod_mk,mul_assoc,mul_left_comm]

omit [∀ i,Nonempty (A i)] in
theorem canonicalSlot_algebra (i : I)
    (live : ∀ j,(Fintype.card (Rest A j) : K) ≠ 0) :
    AlgebraProjection (canonicalSlot (A:=A) (K:=K) i) := by
  let Q := canonicalSlot (A:=A) (K:=K) i
  have fixed (X : Matrix (Word A) (Word A) K) :
      project Q X = X ↔ ∃ Y, X = slotMatrix i Y := by
    have h := canonical_locus (A:=A) (K:=K) live i X
    rw [← flat_project] at h
    refine Iff.trans ?_ h
    exact ⟨fun eq => congrArg flat eq,fun eq => Matrix.ext fun a b => congrFun eq (a,b)⟩
  have image (X : Matrix (Word A) (Word A) K) : ∃ Y,project Q X = slotMatrix i Y := by
    let R := slotReadback (A:=A) (K:=K) i
    let Y : Matrix (A i) (A i) K := fun a b => (R *ᵥ flat X) (a,b)
    refine ⟨Y,?_⟩
    apply funext
    intro a
    apply funext
    intro b
    have h := slotEmbedding_flat (A:=A) (K:=K) i Y
    have hx : flat Y = R *ᵥ flat X := by funext ⟨_,_⟩; rfl
    rw [hx,Matrix.mulVec_mulVec,← flat_project] at h
    exact congrFun h (a,b)
  refine ⟨?_,?_,?_,?_⟩
  · intro X
    exact (fixed _).mpr (image X)
  · apply (fixed _).mpr
    exact ⟨1,(slotMatrix_one i).symm⟩
  · intro X Y hX hY
    obtain ⟨a,rfl⟩ := (fixed X).mp hX
    obtain ⟨b,rfl⟩ := (fixed Y).mp hY
    apply (fixed _).mpr
    exact ⟨a*b,(slotMatrix_mul i a b).symm⟩
  · apply project_trace_of_flip
    intro x y
    simp only [canonicalSlot_standard,Matrix.submatrix_apply,standardProjector,
      Equiv.prodCongr_apply,Prod.map_apply]
    simp [eq_comm,and_left_comm,and_comm]

end Holant.Oracle.Chart.JointFrame
