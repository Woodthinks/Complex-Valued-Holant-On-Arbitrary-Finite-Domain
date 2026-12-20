import Holant.MachineTerminalJointSpecialize
import Holant.ChannelFlagSmithDiagonal

/-! Reciprocal integral frames can be extracted from a diagonalized
idempotent without choosing a basis separately in either fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Chart.Transfer Descent Channel.Filtration.Smith
open scoped Classical

variable {O D T : Type} [CommRing O] [Fintype D] [Fintype T]
  [DecidableEq D] [DecidableEq T]

omit [DecidableEq D] in
/-- A full-row/full-column factorization of an idempotent is already
a reciprocal frame, over the coefficient ring itself. -/
theorem reciprocal_of_split_idempotent
    (U : Matrix D T O) (V : Matrix T D O)
    (L : Matrix T D O) (R : Matrix D T O)
    (lu : L * U = 1) (vr : V * R = 1)
    (idem : (U * V) * (U * V) = U * V) : V * U = 1 := by
  have h := congrArg (fun M : Matrix D D O => L * M * R) idem
  simp only [Matrix.mul_assoc,vr,Matrix.mul_one] at h
  rw [← Matrix.mul_assoc L U,lu,Matrix.one_mul] at h
  exact h

/-- The diagonal factor itself has a split frame indexed by its
nonzero entries, provided those entries are units in the valuation ring. -/
theorem integral_diagonal_frame [DecidableEq O] (N : Matrix D D O)
    (diagonal : ∀ i j,i ≠ j → N i j = 0)
    (unit : ∀ i,N i i ≠ 0 → IsUnit (N i i)) :
    ∃ (U : Matrix D {i // N i i ≠ 0} O) (V : Matrix {i // N i i ≠ 0} D O)
      (L : Matrix {i // N i i ≠ 0} D O) (R : Matrix D {i // N i i ≠ 0} O),
      U * V = N ∧ L * U = 1 ∧ V * R = 1 := by
  let U : Matrix D {i // N i i ≠ 0} O := fun i j => if i = j.val then 1 else 0
  let V : Matrix {i // N i i ≠ 0} D O := fun i j => if i.val = j then N i.val i.val else 0
  let L : Matrix {i // N i i ≠ 0} D O := fun i j => if i.val = j then 1 else 0
  let R : Matrix D {i // N i i ≠ 0} O := fun i j =>
    if i = j.val then ↑((unit j.val j.property).unit⁻¹) else 0
  refine ⟨U,V,L,R,?_,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    by_cases active : N i i ≠ 0
    · rw [Finset.sum_eq_single (⟨i,active⟩ : {i // N i i ≠ 0})]
      · by_cases same : i = j
        · subst j
          simp [U,V]
        · simp [U,V,same,diagonal i j same]
      · intro k _ ne
        have absent : i ≠ k.val := fun eq => ne (Subtype.ext eq.symm)
        simp [U,absent]
      · simp
    · have entry : N i j = 0 := by
        by_cases same : i = j
        · subst j
          exact not_not.mp active
        · exact diagonal i j same
      rw [entry]
      apply Finset.sum_eq_zero
      intro k _
      have absent : i ≠ k.val := by
        intro eq
        subst i
        exact active k.property
      simp [U,absent]
  · ext i j
    rw [Matrix.mul_apply]
    simp [L,U,Matrix.one_apply,Subtype.ext_iff]
  · ext i j
    rw [Matrix.mul_apply]
    by_cases same : i = j
    · subst j
      simp only [V,R,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,Matrix.one_apply_eq]
      exact (unit i.val i.property).unit.val_inv
    · have different : i.val ≠ j.val := fun eq => same (Subtype.ext eq)
      simp [V,R,same,different]

end Holant.Oracle.Chart.JointFrame

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Chart.Transfer Descent Channel.Filtration.Smith
open scoped Classical

variable {D Ω : Type} [Fintype D] [DecidableEq D] [Field Ω] (ν : Place Ω)

theorem rank_two_units {K : Type} [Field K]
    (L R : (Matrix D D K)ˣ) (M : Matrix D D K) : (L.val * M * R.val).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have eq : L.inv * (L.val * M * R.val) * R.inv = M := by
      simp only [Matrix.mul_assoc,R.val_inv,Matrix.mul_one]
      rw [← Matrix.mul_assoc L.inv L.val,L.inv_val,Matrix.one_mul]
    conv_lhs => rw [← eq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A diagonal entry with nonzero complex image has nonzero reduction
when the ranks in the two fibres agree. -/
theorem diagonal_entries_units (N : Matrix D D ν.A)
    (diagonal : ∀ i j,i ≠ j → N i j = 0)
    (ranks : (N.map ν.A.subtype).rank = (N.map ν.reduce).rank) :
    ∀ i,N i i ≠ 0 → IsUnit (N i i) := by
  let support := Finset.univ.filter fun i : D => N i i ≠ 0
  let reduced := Finset.univ.filter fun i : D => ν.reduce (N i i) ≠ 0
  have subset : reduced ⊆ support := by
    intro i hi
    simp only [reduced,support,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    intro z
    exact hi (by rw [z,map_zero])
  have sourceDiag : N.map ν.A.subtype = Matrix.diagonal (fun i => (N i i : ℂ)) := by
    ext i j
    by_cases same : i = j
    · subst j; simp
    · simp [same,diagonal i j same]
  have targetDiag : N.map ν.reduce = Matrix.diagonal (fun i => ν.reduce (N i i)) := by
    ext i j
    by_cases same : i = j
    · subst j; simp
    · simp [same,diagonal i j same]
  have card : support.card = reduced.card := by
    rw [sourceDiag,targetDiag,Matrix.rank_diagonal,Matrix.rank_diagonal] at ranks
    simpa [support,reduced,Fintype.card_subtype] using ranks
  have same : support = reduced := (Finset.eq_of_subset_of_card_le subset card.le).symm
  intro i hi
  have member : i ∈ support := by simp [support,hi]
  have nonzero : ν.reduce (N i i) ≠ 0 := by simpa [reduced,same] using member
  rw [ν.A.valuation_eq_one_iff]
  exact (ν.unit_iff _).mp nonzero

theorem integral_frame_of_diagonalization (A : Matrix D D ν.A)
    (idem : A * A = A)
    (ranks : (A.map ν.A.subtype).rank = (A.map ν.reduce).rank) :
    ∃ (U : Matrix D (Fin (A.map ν.reduce).rank) ν.A)
      (V : Matrix (Fin (A.map ν.reduce).rank) D ν.A),
      U * V = A ∧ V * U = 1 := by
  obtain ⟨l,r,apart⟩ := diagonalize ν.A (A.map ν.A.subtype) (s := Finset.univ) (by simp [Apart])
  let N := l.val * A * r.val
  have diag (i j : D) (different : i ≠ j) : N i j = 0 := by
    have h := apart i j different (by simp)
    apply ν.A.subtype_injective
    change N.map ν.A.subtype i j = ν.A.subtype 0
    rw [map_zero]
    unfold N
    rw [Matrix.map_mul,Matrix.map_mul]
    exact h
  let lc : (Matrix D D ℂ)ˣ := Units.map ν.A.subtype.mapMatrix.toMonoidHom l
  let rc : (Matrix D D ℂ)ˣ := Units.map ν.A.subtype.mapMatrix.toMonoidHom r
  let lk : (Matrix D D Ω)ˣ := Units.map ν.reduce.mapMatrix.toMonoidHom l
  let rk : (Matrix D D Ω)ˣ := Units.map ν.reduce.mapMatrix.toMonoidHom r
  have sameRank : (N.map ν.A.subtype).rank = (N.map ν.reduce).rank := by
    calc
      _ = (A.map ν.A.subtype).rank := by
        unfold N
        rw [Matrix.map_mul,Matrix.map_mul]
        exact rank_two_units lc rc (A.map ν.A.subtype)
      _ = (A.map ν.reduce).rank := ranks
      _ = (N.map ν.reduce).rank := by
        symm
        unfold N
        rw [Matrix.map_mul,Matrix.map_mul]
        exact rank_two_units lk rk (A.map ν.reduce)
  have allUnits := diagonal_entries_units ν N diag sameRank
  obtain ⟨E,F,L,R,ef,le,fr⟩ := integral_diagonal_frame N diag allUnits
  let U₀ := l.inv * E
  let V₀ := F * r.inv
  let L₀ := L * l.val
  let R₀ := r.val * R
  have uv : U₀ * V₀ = A := by
    unfold U₀ V₀
    rw [Matrix.mul_assoc,← Matrix.mul_assoc E F r.inv]
    have ef' : E * F = N := ef
    rw [ef']
    simp only [N,Matrix.mul_assoc,r.val_inv,Matrix.mul_one]
    rw [← Matrix.mul_assoc l.inv l.val,l.inv_val,Matrix.one_mul]
  have left : L₀ * U₀ = 1 := by
    simp only [L₀,U₀,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc l.val l.inv E,l.val_inv,Matrix.one_mul,le]
  have right : V₀ * R₀ = 1 := by
    simp only [V₀,R₀,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc r.inv r.val R,r.inv_val,Matrix.one_mul,fr]
  have vu : V₀ * U₀ = 1 := reciprocal_of_split_idempotent U₀ V₀ L₀ R₀ left right (by rw [uv,idem])
  have targetUV : U₀.map ν.reduce * V₀.map ν.reduce = A.map ν.reduce := by rw [← Matrix.map_mul,uv]
  have targetVU : V₀.map ν.reduce * U₀.map ν.reduce = 1 := by rw [← Matrix.map_mul,vu,Matrix.map_one] <;> simp
  have card : Fintype.card {i : D // N i i ≠ 0} = (A.map ν.reduce).rank := by
    simpa using (rank_of_paired_frame targetUV targetVU).symm
  let e : Fin (A.map ν.reduce).rank ≃ {i : D // N i i ≠ 0} :=
    Fintype.equivOfCardEq (by simpa using card.symm)
  refine ⟨U₀.submatrix id e,V₀.submatrix e id,?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,uv,Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,vu,Matrix.submatrix_one_equiv]

/-- Any idempotent whose rank survives reduction admits one integral
reciprocal frame, giving matched frames in the complex and residue fibres. -/
theorem Along.idempotent_frame
    {P : Matrix D D ℂ} {Q : Matrix D D Ω} (h : Along ν P Q)
    (idem : P * P = P) (ranks : P.rank = Q.rank) :
    ∃ (U : Matrix D (Fin Q.rank) ℂ) (V : Matrix (Fin Q.rank) D ℂ)
      (u : Matrix D (Fin Q.rank) Ω) (v : Matrix (Fin Q.rank) D Ω),
      Along ν U u ∧ Along ν V v ∧ U * V = P ∧ V * U = 1 ∧ u * v = Q ∧ v * u = 1 := by
  obtain ⟨A,hA,hQ⟩ := h
  have square : A * A = A := by
    apply Matrix.ext fun i j => ν.A.subtype_injective ?_
    have eq := idem
    rw [← hA,← Matrix.map_mul] at eq
    exact congrFun (congrFun eq i) j
  have same : (A.map ν.A.subtype).rank = (A.map ν.reduce).rank := by rw [hA,hQ,ranks]
  obtain ⟨U,V,uv,vu⟩ := integral_frame_of_diagonalization ν A square same
  rw [← hQ]
  refine ⟨U.map ν.A.subtype,V.map ν.A.subtype,U.map ν.reduce,V.map ν.reduce,
    ⟨U,rfl,rfl⟩,⟨V,rfl,rfl⟩,?_,?_,?_,?_⟩
  · rw [← Matrix.map_mul,uv,hA]
  · rw [← Matrix.map_mul,vu,Matrix.map_one] <;> simp
  · rw [← Matrix.map_mul,uv]
  · rw [← Matrix.map_mul,vu,Matrix.map_one] <;> simp

end Holant.Oracle.Chart.JointFrame
