import Holant.MachineTerminalSimpleAlgebra

/-! The fixed points of a self-adjoint slot projection form a
semisimple algebra whenever they are closed under multiplication. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Holant.Oracle.Chart.Transfer Weyl
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

structure AlgebraProjection (Q : Matrix (D × D) (D × D) K) : Prop where
  idempotent : ∀ X,project Q (project Q X) = project Q X
  unit : project Q 1 = 1
  product : ∀ X Y,project Q X = X → project Q Y = Y → project Q (X * Y) = X * Y
  trace : ∀ X Y,(project Q X * Y).trace = (X * project Q Y).trace

/-- These finitely many polynomial equations do not require choosing
residue lifts of arbitrary field elements. -/
structure AlgebraProjectionUnits {R : Type} [CommRing R]
    (Q : Matrix (D × D) (D × D) R) : Prop where
  idempotent : ∀ a b,project Q (project Q (Matrix.single a b 1)) = project Q (Matrix.single a b 1)
  unit : project Q 1 = 1
  product : ∀ a b c d,
    project Q (project Q (Matrix.single a b 1) * project Q (Matrix.single c d 1)) =
      project Q (Matrix.single a b 1) * project Q (Matrix.single c d 1)
  trace : ∀ a b c d,
    (project Q (Matrix.single a b 1) * Matrix.single c d 1).trace =
      (Matrix.single a b 1 * project Q (Matrix.single c d 1)).trace

/-- The same projector equations on an active sector use P as the
identity of the corner algebra. -/
structure CornerProjection (Q : Matrix (D × D) (D × D) K) (P : Matrix D D K) : Prop where
  idempotent : ∀ X,project Q (project Q X) = project Q X
  unit : project Q P = P
  supported : ∀ X,P * project Q X = project Q X ∧ project Q X * P = project Q X
  product : ∀ X Y,project Q X = X → project Q Y = Y → project Q (X * Y) = X * Y
  trace : ∀ X Y,(project Q X * Y).trace = (X * project Q Y).trace

structure CornerProjectionUnits {R : Type} [CommRing R]
    (Q : Matrix (D × D) (D × D) R) (P : Matrix D D R) : Prop where
  idempotent : ∀ a b,project Q (project Q (Matrix.single a b 1)) = project Q (Matrix.single a b 1)
  unit : project Q P = P
  left : ∀ a b,P * project Q (Matrix.single a b 1) = project Q (Matrix.single a b 1)
  right : ∀ a b,project Q (Matrix.single a b 1) * P = project Q (Matrix.single a b 1)
  product : ∀ a b c d,
    project Q (project Q (Matrix.single a b 1) * project Q (Matrix.single c d 1)) =
      project Q (Matrix.single a b 1) * project Q (Matrix.single c d 1)
  trace : ∀ a b c d,
    (project Q (Matrix.single a b 1) * Matrix.single c d 1).trace =
      (Matrix.single a b 1 * project Q (Matrix.single c d 1)).trace

namespace CornerProjection
variable {Q : Matrix (D × D) (D × D) K} {P : Matrix D D K}

theorem matrix_support (h : CornerProjection Q P) :
    stack P P * Q * stack P P = Q := by
  have left : stack P P * Q = Q := by
    ext ⟨i,j⟩ ⟨a,b⟩
    have support := h.supported (Matrix.single a b 1)
    rw [project_single] at support
    change (stack P P *ᵥ flat (projectionEntry Q a b)) (i,j) = _
    rw [← flat_stack,support.1,support.2]
    rfl
  have flip (i j a b : D) : Q (i,j) (a,b) = Q (b,a) (j,i) := by
    have eq := h.trace (Matrix.single a b 1) (Matrix.single j i 1)
    rw [Matrix.trace_mul_comm] at eq
    simp only [Matrix.trace_single_mul,one_smul,project_single] at eq
    exact eq
  have right : Q * stack P P = Q := by
    ext ⟨i,j⟩ ⟨a,b⟩
    have l := congrFun (congrFun left (b,a)) (j,i)
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm] at l
    rw [Matrix.mul_apply,Fintype.sum_prod_type,flip i j a b,← l]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [flip i j x y]
    simp only [stack,Matrix.kronecker_apply,Matrix.transpose_apply]
    ring
  rw [left,right]

theorem toUnits (h : CornerProjection Q P) : CornerProjectionUnits Q P where
  idempotent _ _ := h.idempotent _
  unit := h.unit
  left _ _ := (h.supported _).1
  right _ _ := (h.supported _).2
  product _ _ _ _ := h.product _ _ (h.idempotent _) (h.idempotent _)
  trace _ _ _ _ := h.trace _ _

end CornerProjection

namespace CornerProjectionUnits
variable {Q : Matrix (D × D) (D × D) K} {P : Matrix D D K} (h : CornerProjectionUnits Q P)

theorem specialize {Ω : Type} [Field Ω] (v : Descent.Place Ω)
    {Q : Matrix (D × D) (D × D) ℂ} {R : Matrix (D × D) (D × D) Ω}
    {P : Matrix D D ℂ} {S : Matrix D D Ω}
    (hq : Along v Q R) (hp : Along v P S) (h : CornerProjectionUnits Q P) :
    CornerProjectionUnits R S := by
  have transfer {X Y : Matrix D D ℂ} {X' Y' : Matrix D D Ω}
      (hx : Along v X X') (hy : Along v Y Y') (eq : X = Y) : X' = Y' := by
    rw [eq] at hx
    exact same_along hx hy
  have entries := projectionEntry_along v hq
  constructor
  · intro a b
    rw [project_single]
    apply transfer (project_along v hq (entries a b)) (entries a b)
    simpa only [project_single] using h.idempotent a b
  · exact transfer (project_along v hq hp) hp h.unit
  · intro a b
    rw [project_single]
    apply transfer (hp.mul (entries a b)) (entries a b)
    simpa only [project_single] using h.left a b
  · intro a b
    rw [project_single]
    apply transfer ((entries a b).mul hp) (entries a b)
    simpa only [project_single] using h.right a b
  · intro a b c d
    rw [project_single,project_single]
    have prod := (entries a b).mul (entries c d)
    apply transfer (project_along v hq prod) prod
    simpa only [project_single] using h.product a b c d
  · intro a b c d
    have eq := h.trace a b c d
    rw [Matrix.trace_mul_comm] at eq ⊢
    simp only [project_single,Matrix.trace_single_mul,one_smul] at eq ⊢
    obtain ⟨A,src,dst⟩ := hq
    rw [← src] at eq
    rw [← dst]
    have e : A (d,c) (a,b) = A (b,a) (c,d) := v.A.subtype_injective eq
    exact congrArg v.reduce e

private theorem extend_units (C : Matrix D D K → Prop)
    (zero : C 0) (add : ∀ X Y, C X → C Y → C (X + Y))
    (scale : ∀ (c : K) X,C X → C (c • X))
    (units : ∀ a b, C (Matrix.single a b 1)) (X : Matrix D D K) : C X := by
  induction X using Matrix.induction_on' with
  | h_zero => exact zero
  | h_add X Y x y => exact add X Y x y
  | h_std_basis a b c =>
    rw [← show c • Matrix.single a b (1 : K) = Matrix.single a b c by simp]
    exact scale c _ (units a b)

include h in
theorem toCornerProjection : CornerProjection Q P := by
  have zero : project Q 0 = 0 := map_zero (projectLinear Q)
  have add (X Y) : project Q (X + Y) = project Q X + project Q Y :=
    map_add (projectLinear Q) _ _
  have scale (c : K) (X) : project Q (c • X) = c • project Q X :=
    map_smul (projectLinear Q) _ _
  refine ⟨?_,h.unit,?_,?_,?_⟩
  · intro X
    refine extend_units (fun U => project Q (project Q U) = project Q U)
      ?_ ?_ ?_ h.idempotent X
    · simp only [zero]
    · intro U V hu hv
      simp only [add,hu,hv]
    · intro c U hu
      simp only [scale,hu]
  · intro X
    refine extend_units (fun U => P * project Q U = project Q U ∧ project Q U * P = project Q U)
      ?_ ?_ ?_ (fun a b => ⟨h.left a b,h.right a b⟩) X
    · simp only [zero,Matrix.mul_zero,Matrix.zero_mul,and_self]
    · intro U V hu hv
      simp only [add,Matrix.mul_add,Matrix.add_mul,hu.1,hu.2,hv.1,hv.2,and_self]
    · intro c U hu
      simp only [scale,Matrix.mul_smul,Matrix.smul_mul,hu.1,hu.2,and_self]
  · intro X Y hX hY
    have pair : project Q (project Q X * project Q Y) = project Q X * project Q Y := by
      refine extend_units (fun U => project Q (project Q U * project Q Y) =
        project Q U * project Q Y) ?_ ?_ ?_ ?_ X
      · simp only [zero,Matrix.zero_mul]
      · intro U V hu hv
        simp only [add,Matrix.add_mul,hu,hv]
      · intro c U hu
        simp only [scale,Matrix.smul_mul,hu]
      · intro a b
        let T := project Q (Matrix.single a b 1)
        refine extend_units (fun V => project Q (T * project Q V) = T * project Q V)
          ?_ ?_ ?_ (h.product a b) Y
        · simp only [zero,Matrix.mul_zero]
        · intro U V hu hv
          simp only [add,Matrix.mul_add,hu,hv]
        · intro c U hu
          simp only [scale,Matrix.mul_smul,hu]
    simpa only [hX,hY] using pair
  · intro X Y
    refine extend_units (fun U => (project Q U * Y).trace = (U * project Q Y).trace)
      ?_ ?_ ?_ ?_ X
    · simp only [zero,Matrix.zero_mul]
    · intro U V hu hv
      simp only [add,Matrix.add_mul,Matrix.trace_add,hu,hv]
    · intro c U hu
      simp only [scale,Matrix.smul_mul,Matrix.trace_smul,hu]
    · intro a b
      let T := Matrix.single a b (1 : K)
      refine extend_units (fun V => (project Q T * V).trace = (T * project Q V).trace)
        ?_ ?_ ?_ (h.trace a b) Y
      · simp only [zero,Matrix.mul_zero]
      · intro U V hu hv
        simp only [add,Matrix.mul_add,Matrix.trace_add,hu,hv]
      · intro c U hu
        simp only [scale,Matrix.mul_smul,Matrix.trace_smul,hu]

end CornerProjectionUnits

namespace AlgebraProjectionUnits
variable {Q : Matrix (D × D) (D × D) K} (h : AlgebraProjectionUnits Q)

theorem corner (h : AlgebraProjectionUnits Q) : CornerProjectionUnits Q 1 :=
  ⟨h.idempotent,h.unit,fun _ _ => Matrix.one_mul _,fun _ _ => Matrix.mul_one _,h.product,h.trace⟩

theorem specialize {Ω : Type} [Field Ω] (v : Descent.Place Ω)
    {Q : Matrix (D × D) (D × D) ℂ} {R : Matrix (D × D) (D × D) Ω}
    (along : Along v Q R) (h : AlgebraProjectionUnits Q) : AlgebraProjectionUnits R := by
  have one : Along v (1 : Matrix D D ℂ) (1 : Matrix D D Ω) :=
    ⟨1,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_one _ (map_zero _) (map_one _)⟩
  have transferred := h.corner.specialize v along one
  exact ⟨transferred.idempotent,transferred.unit,transferred.product,transferred.trace⟩

include h in
theorem toAlgebraProjection : AlgebraProjection Q := by
  have result := h.corner.toCornerProjection
  exact ⟨result.idempotent,result.unit,result.product,result.trace⟩

end AlgebraProjectionUnits

namespace AlgebraProjection
variable {Q : Matrix (D × D) (D × D) K} (h : AlgebraProjection Q)

include h in
theorem toUnits : AlgebraProjectionUnits Q where
  idempotent _ _ := h.idempotent _
  unit := h.unit
  product _ _ _ _ := h.product _ _ (h.idempotent _) (h.idempotent _)
  trace _ _ _ _ := h.trace _ _

def algebra : Subalgebra K (Matrix D D K) where
  carrier := {X | project Q X = X}
  add_mem' := by
    intro a b ha hb
    change project Q a = a at ha
    change project Q b = b at hb
    change project Q (a+b) = a+b
    rw [show project Q (a+b) = project Q a + project Q b from map_add (projectLinear Q) _ _,ha,hb]
  mul_mem' := by
    intro a b ha hb
    exact h.product a b ha hb
  zero_mem' := map_zero (projectLinear Q)
  one_mem' := h.unit
  algebraMap_mem' c := by
    change project Q (algebraMap K (Matrix D D K) c) = _
    rw [Algebra.algebraMap_eq_smul_one]
    exact (map_smul (projectLinear Q) c 1).trans (congrArg (c • ·) h.unit)

theorem regular : TraceRegular h.algebra :=
  TraceRegular.of_projection h.algebra (project Q) (fun X => h.idempotent X)
    (fun _ hX => hX) h.trace

theorem blocks [IsAlgClosed K] :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i,NeZero (d i)) ∧
      Nonempty (h.algebra ≃ₐ[K] ∀ i,Matrix (Fin (d i)) (Fin (d i)) K) :=
  h.regular.blocks

theorem entry_mem (a b : D) : projectionEntry Q a b ∈ h.algebra := by
  rw [← project_single]
  exact h.idempotent _

theorem fixed_in_entry_span (X : Matrix D D K) (fixed : X ∈ h.algebra) :
    X ∈ Space (fun p : D × D => projectionEntry Q p.1 p.2) := by
  change project Q X = X at fixed
  rw [← fixed]
  have eq : project Q X = ∑ p : D × D, X p.1 p.2 • projectionEntry Q p.1 p.2 := by
    ext i j
    simp only [project,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,projectionEntry]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [eq]
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _ (marked (P := fun p : D × D => projectionEntry Q p.1 p.2) p)

theorem central_scalar [Nonempty D] {n : ℕ} (identity : CasimirIdentity Q 1 n)
    (dimension : (Fintype.card D : K) ≠ 0) (X : Matrix D D K)
    (member : X ∈ h.algebra) (central : ∀ Y ∈ h.algebra,Commute X Y) :
    X = ((Fintype.card D : K)⁻¹ * X.trace) • (1 : Matrix D D K) := by
  apply central_scalar_of_identity Q 1 X n (Fintype.card D) dimension identity
  · exact h.unit
  · simp [Matrix.trace_one]
  · exact Matrix.one_mul _
  · exact member
  · intro a b
    exact Matrix.one_mul _
  · intro a b
    exact central _ (h.entry_mem a b)

theorem one_block [Nonempty D] [IsAlgClosed K] {n : ℕ} (identity : CasimirIdentity Q 1 n)
    (dimension : (Fintype.card D : K) ≠ 0) :
    ∃ s : ℕ,0 < s ∧ Nonempty (h.algebra ≃ₐ[K] Matrix (Fin s) (Fin s) K) := by
  apply one_block_of_scalar_center _ h.regular
  intro X member central
  exact ⟨(Fintype.card D : K)⁻¹ * X.trace,h.central_scalar identity dimension X member central⟩

theorem units [Nonempty D] [IsAlgClosed K] {n : ℕ} (identity : CasimirIdentity Q 1 n)
    (dimension : (Fintype.card D : K) ≠ 0)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ (s m : ℕ) (U : Fin s → Fin s → Matrix D D K), 0 < s ∧
      SimpleUnits U ∧ Pieces (fun _ : Unit => U) (fun _ => m) ∧
      Space (Pieces.entries (fun _ : Unit => U)) = h.algebra.toSubmodule ∧
      flattenProjection (Pieces.normalized (fun _ : Unit => U) (fun _ => m)) = Q := by
  obtain ⟨s,hs,⟨e⟩⟩ := h.one_block identity dimension
  obtain ⟨m,U,hU,span⟩ := pieces_of_one_block _ hs e characteristic
  have one : (1 : Matrix D D K) ∈ Space (Pieces.entries (fun _ : Unit => U)) := by
    rw [span]
    exact h.algebra.one_mem
  have proj := hU.projected
  rw [span] at proj
  let R := Pieces.normalized (fun _ : Unit => U) (fun _ => m)
  have eq (X : Matrix D D K) : readPair R X = project Q X := by
    symm
    apply (proj X _).mp
    refine ⟨h.idempotent X,fun Y hy => ?_⟩
    rw [h.trace,show project Q Y = Y from hy]
  have same : flattenProjection R = Q := by
    ext ⟨i,j⟩ ⟨k,l⟩
    have z := eq (Matrix.single k l 1)
    rw [← flattenProjection_entry,project_single] at z
    exact congrFun (congrFun z i) j
  exact ⟨s,m,U,hs,SimpleUnits.of_spanning_pieces m hU one,hU,span,same⟩

end AlgebraProjection
end Holant.Oracle.Chart.JointFrame
