import Holant.MachineTerminalCasimir
import Holant.ResidueMatrixPieces
import Holant.ResidueCentralAtoms
import Holant.MachineJointMatrixUnits

/-! A matched terminal slot is a trace-regular algebra. A Casimir
identity for its projection proves that its centre is scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Holant.Oracle.Chart.Transfer
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

def flattenProjection (Q : Matrix (D × D) (D × D) K) : Matrix (D × D) (D × D) K :=
  fun x y => Q (x.1,y.2) (x.2,y.1)

omit [DecidableEq D] in
theorem flattenProjection_read (Q : Matrix (D × D) (D × D) K) (X : Matrix D D K) :
    project (flattenProjection Q) X = readPair Q X := by
  ext a b
  simp only [project,flattenProjection,readPair,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem flattenProjection_entry (Q : Matrix (D × D) (D × D) K) (a b : D) :
    projectionEntry (flattenProjection Q) a b = readPair Q (Matrix.single a b 1) := by
  ext x y
  simp [projectionEntry,flattenProjection,readPair,Matrix.single_apply,ite_and]

theorem span_entries_commute (Q R : Matrix (D × D) (D × D) K)
    (h : ∀ a b c d,Commute (projectionEntry Q a b) (projectionEntry R c d))
    (X Y : Matrix D D K)
    (hx : X ∈ Space (fun p : D × D => projectionEntry Q p.1 p.2))
    (hy : Y ∈ Space (fun p : D × D => projectionEntry R p.1 p.2)) :
    Commute X Y := by
  unfold Space at hx hy
  induction hx using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨⟨a,b⟩,rfl⟩ := hX
    induction hy using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨⟨c,d⟩,rfl⟩ := hY
      exact h a b c d
    | zero => exact Commute.zero_right _
    | add Y Z _ _ hY hZ => exact hY.add_right hZ
    | smul c Y _ hY => exact hY.smul_right c
  | zero => exact Commute.zero_left _
  | add X Z _ _ hX hZ => exact hX.add_left hZ
  | smul c X _ hX => exact hX.smul_left c

omit [DecidableEq D] in
/-- The flattened trace projector of a simple block has rank equal to
the square of its matrix-unit dimension. -/
theorem simple_projection_rank {A : Type} [Fintype A] [DecidableEq A]
    (U : A → A → Matrix D D K) (m : ℕ)
    (h : Pieces (fun _ : Unit => U) (fun _ => m)) :
    (flattenProjection (Pieces.normalized (fun _ : Unit => U) (fun _ => m))).rank =
      Fintype.card A ^ 2 := by
  let E : Matrix (D × D) (A × A) K := fun z t => U t.1 t.2 z.1 z.2
  let R : Matrix (A × A) (D × D) K := fun t z => (m : K)⁻¹ * U t.2 t.1 z.2 z.1
  have inverse : R * E = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    have pair := h.pairing (⟨(),a,b⟩ : Pieces.Tag (fun _ : Unit => A)) ⟨(),c,d⟩
    simp only [Pieces.mates,Pieces.entries,Matrix.trace_smul,Matrix.smul_mul,smul_eq_mul] at pair
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.one_apply,
      Sigma.mk.inj_iff,heq_eq_eq,true_and,R,E,Finset.mul_sum,mul_assoc] using pair
  have product : E * R = flattenProjection (Pieces.normalized (fun _ : Unit => U) (fun _ => m)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [E,R,flattenProjection,Pieces.normalized,
      Fintype.sum_unique,Pieces.part,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.kronecker_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have rank := rank_of_paired_frame product inverse
  simpa only [Fintype.card_prod,pow_two] using rank

variable {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
  {F : Matrix (D × Y) Z K} {G : Matrix Z (D × Y) K}
  {T : Matrix D D K} {Q : Matrix (D × D) (D × D) K}

theorem record_central_scalar (h : Record F G T 1 Q) {n : ℕ}
    (identity : CasimirIdentity (flattenProjection Q) 1 n)
    (dimension : (Fintype.card D : K) ≠ 0)
    (X : Matrix D D K) (member : Chart.Supported F 1 X)
    (central : ∀ Y, Chart.Supported F 1 Y → Commute X Y) :
    X = ((Fintype.card D : K)⁻¹ * X.trace) • (1 : Matrix D D K) := by
  apply central_scalar_of_identity (flattenProjection Q) 1 X n (Fintype.card D) dimension identity
  · rw [flattenProjection_read]
    apply h.identity
    exact ⟨Matrix.mul_one _,1,rfl⟩
  · simp [Matrix.trace_one]
  · exact Matrix.one_mul _
  · rw [flattenProjection_read]
    exact h.identity member
  · intro a b
    exact Matrix.one_mul _
  · intro a b
    rw [flattenProjection_entry]
    exact central _ (h.into _)

/-- A split algebra whose centre consists of ambient scalars has at
most one simple component. -/
theorem split_index_subsingleton {I : Type}
    {B : I → Type} [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] [∀ i,Nonempty (B i)]
    (A : Subalgebra K (Matrix D D K))
    (e : (∀ i,Matrix (B i) (B i) K) ≃ₐ[K] A)
    (scalar : ∀ X ∈ A, (∀ Y ∈ A,Commute X Y) → ∃ c : K,X = c • (1 : Matrix D D K)) :
    Subsingleton I := by
  have central (i : I) : ∃ c : K, (e (Pi.single i 1)).val = c • (1 : Matrix D D K) := by
    apply scalar _ (e (Pi.single i 1)).property
    intro Y hY
    let z : A := ⟨Y,hY⟩
    have hc := (centralAtom_map e.toRingEquiv (centralAtom_single (K:=K) (B:=B) i)).1 z
    exact hc.map A.val
  refine ⟨fun i j => ?_⟩
  by_contra ne
  obtain ⟨c,hc⟩ := central i
  have pi : (Pi.single i 1 : ∀ k, Matrix (B k) (B k) K) = c • 1 := by
    apply e.injective
    rw [map_smul,map_one]
    exact Subtype.ext hc
  let a : B i := Classical.choice inferInstance
  let b : B j := Classical.choice inferInstance
  have one := congrFun (congrFun (congrFun pi i) a) a
  have zero := congrFun (congrFun (congrFun pi j) b) b
  simp only [Pi.single_eq_same,Pi.smul_apply,Pi.one_apply,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one] at one
  simp only [Pi.single_eq_of_ne (Ne.symm ne),Matrix.zero_apply,Pi.smul_apply,Pi.one_apply,
    Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at zero
  exact one_ne_zero (one.trans zero.symm)

theorem one_block_of_scalar_center [Nonempty D] [IsAlgClosed K]
    (A : Subalgebra K (Matrix D D K)) (regular : TraceRegular A)
    (scalar : ∀ X ∈ A, (∀ Y ∈ A,Commute X Y) → ∃ c : K,X = c • (1 : Matrix D D K)) :
    ∃ s : ℕ, 0 < s ∧ Nonempty (A ≃ₐ[K] Matrix (Fin s) (Fin s) K) := by
  obtain ⟨count,sizes,positive,⟨e⟩⟩ := regular.blocks
  let _ (i : Fin count) : Nonempty (Fin (sizes i)) :=
    ⟨⟨0,Nat.pos_of_ne_zero (positive i).out⟩⟩
  let _ : Subsingleton (Fin count) := split_index_subsingleton A e.symm scalar
  have existsIndex : Nonempty (Fin count) := by
    by_contra! empty
    have eq : (0 : A) = 1 := e.injective (Subsingleton.elim _ _)
    have val := congrArg Subtype.val eq
    exact (one_ne_zero : (1 : Matrix D D K) ≠ 0) val.symm
  let i : Fin count := Classical.choice existsIndex
  let read : (∀ j : Fin count,Matrix (Fin (sizes j)) (Fin (sizes j)) K) ≃ₐ[K]
      Matrix (Fin (sizes i)) (Fin (sizes i)) K := {
    toFun z := z i
    invFun z j := (Subsingleton.elim i j) ▸ z
    left_inv z := by funext j; have e := Subsingleton.elim i j; subst j; rfl
    right_inv z := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl }
  exact ⟨sizes i,Nat.pos_of_ne_zero (positive i).out,⟨e.trans read⟩⟩

theorem record_one_block [Nonempty D] [IsAlgClosed K] (h : Record F G T 1 Q) {n : ℕ}
    (identity : CasimirIdentity (flattenProjection Q) 1 n)
    (dimension : (Fintype.card D : K) ≠ 0) :
    ∃ s : ℕ, 0 < s ∧ Nonempty (transportAlgebra F ≃ₐ[K] Matrix (Fin s) (Fin s) K) := by
  apply one_block_of_scalar_center _ (transport_trace h.projected)
  intro X member central
  exact ⟨(Fintype.card D : K)⁻¹ * X.trace,
    record_central_scalar h identity dimension X member central⟩

theorem pieces_of_one_block (A : Subalgebra K (Matrix D D K)) {s : ℕ}
    (hs : 0 < s) (e : A ≃ₐ[K] Matrix (Fin s) (Fin s) K)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ (m : ℕ) (U : Fin s → Fin s → Matrix D D K),
      Pieces (fun _ : Unit => U) (fun _ => m) ∧
      Space (Pieces.entries (fun _ : Unit => U)) = A.toSubmodule := by
  let unit : (∀ _ : Unit,Matrix (Fin s) (Fin s) K) ≃ₐ[K] Matrix (Fin s) (Fin s) K := {
    toFun z := z ()
    invFun z := fun _ => z
    left_inv z := by funext i; cases i; rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl }
  obtain ⟨V,m,hV,span⟩ := pieces_of_split (I := Unit) (B := fun _ => Fin s)
    (unit.trans e.symm) (fun _ => ⟨0,hs⟩) characteristic
  exact ⟨m (),V (),hV,span⟩

/-- Extract matrix units for the unique residue block and retain the
same trace projector used by the scan. -/
theorem record_simple_units [Nonempty D] [IsAlgClosed K] (h : Record F G T 1 Q) {n : ℕ}
    (identity : CasimirIdentity (flattenProjection Q) 1 n)
    (dimension : (Fintype.card D : K) ≠ 0)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ (s m : ℕ) (U : Fin s → Fin s → Matrix D D K), 0 < s ∧
      Pieces (fun _ : Unit => U) (fun _ => m) ∧
      Space (Pieces.entries (fun _ : Unit => U)) = (transportAlgebra F).toSubmodule ∧
      Pieces.normalized (fun _ : Unit => U) (fun _ => m) = Q := by
  obtain ⟨s,hs,⟨e⟩⟩ := record_one_block h identity dimension
  obtain ⟨m,U,hU,span⟩ := pieces_of_one_block _ hs e characteristic
  have proj := hU.projected
  rw [span] at proj
  exact ⟨s,m,U,hs,hU,span,Projection.unique proj h.projected⟩

theorem record_unital_units [Nonempty D] [IsAlgClosed K] (h : Record F G T 1 Q) {n : ℕ}
    (identity : CasimirIdentity (flattenProjection Q) 1 n)
    (dimension : (Fintype.card D : K) ≠ 0)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ (s m : ℕ) (U : Fin s → Fin s → Matrix D D K), 0 < s ∧
      SimpleUnits U ∧ Pieces (fun _ : Unit => U) (fun _ => m) ∧
      Space (Pieces.entries (fun _ : Unit => U)) = (transportAlgebra F).toSubmodule ∧
      Pieces.normalized (fun _ : Unit => U) (fun _ => m) = Q := by
  obtain ⟨s,m,U,hs,units,span,eq⟩ := record_simple_units h identity dimension characteristic
  have one : (1 : Matrix D D K) ∈ Space (Pieces.entries (fun _ : Unit => U)) := by
    rw [span]
    exact (transportAlgebra F).one_mem
  exact ⟨s,m,U,hs,SimpleUnits.of_spanning_pieces m units one,units,span,eq⟩

omit [DecidableEq D] in
theorem simple_units_dimension {s t m : ℕ}
    (U : Fin s → Fin s → Matrix D D K)
    (units : Pieces (fun _ : Unit => U) (fun _ => m))
    (Q : Matrix (D × D) (D × D) K)
    (same : flattenProjection (Pieces.normalized (fun _ : Unit => U) (fun _ => m)) = Q)
    (rank : Q.rank = t ^ 2) : s = t := by
  apply Nat.pow_left_injective (n := 2) (by decide)
  have h := simple_projection_rank U m units
  rw [same,rank,Fintype.card_fin] at h
  exact h.symm

end Holant.Oracle.Chart.JointFrame
