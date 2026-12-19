import Holant.ClassicalRouteMenus

/-! The common bound on sector labels allows different physical
sites to use the same ordinal alphabet. The matrix alphabet can be
relabelled at the same time. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Pauli.Route
open Matrix Channel Cook.Directed ClassicalSum.Cycle Transition
open scoped Classical

variable {α D X Y I J : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Bundle α} {S : Set (Gate G D)}
  {U V : Placement α D X} {P : I → Op X} {Q : J → Op X}

def placement (U : Placement α D X) (e : Y ≃ X) : Placement α D Y where
  bundle := U.bundle
  sign := U.sign
  basis := U.basis.trans e.symm

omit [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem order (U : Placement α D X) (e : Y ≃ X) :
    Placement.Order (placement U e) U e :=
  ⟨fun _ => Equiv.refl _,fun x y => (e.apply_symm_apply (U.view x y)).symm⟩

section Matrices
omit [DecidableEq X] [DecidableEq Y]
variable {K : Type} [Field K] {A B M T : Matrix X X K} {S₀ : MapOn X K} {p : Prop}
  (e : Y ≃ X)

private theorem trace_reindex (A : Matrix X X K) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp fun i => A i i

private theorem support_reindex (h : Support A) : Support (A.submatrix e e) :=
  ⟨by rw [Matrix.submatrix_mul_equiv A A e e e,h.square],by rw [trace_reindex]; exact h.unit⟩

private theorem pure_reindex (h : Pure A B M T) :
    Pure (A.submatrix e e) (B.submatrix e e) (M.submatrix e e) (T.submatrix e e) :=
  ⟨by rw [Matrix.submatrix_mul_equiv M T e e e,h.right],
    by rw [Matrix.submatrix_mul_equiv T M e e e,h.left],
    by rw [Matrix.submatrix_mul_equiv A M e e e,h.onP],
    by rw [Matrix.submatrix_mul_equiv B T e e e,h.onQ]⟩

theorem step_reindex (h : Step A B M S₀ p) :
    Step (A.submatrix e e) (B.submatrix e e) (M.submatrix e e)
      (S₀.submatrix (e.prodCongr e) (e.prodCongr e)) p := by
  refine ⟨support_reindex e h.start,support_reindex e h.finish,?_,?_⟩
  · intro hp
    obtain ⟨N,hn,rfl⟩ := h.pure hp
    exact ⟨N.submatrix e e,pure_reindex e hn,rfl⟩
  · intro hp
    rw [h.product hp]
    ext i j
    simp only [Z,Matrix.submatrix_apply,Matrix.of_apply,Equiv.prodCongr_apply,
      Prod.map_fst,Prod.map_snd,trace_reindex]

end Matrices

variable {b : ℕ}

def padSectors (P : I → Op X) (a : I ↪ Fin b) (e : Y ≃ X) (k : Fin b) : Op Y :=
  if h : k ∈ Set.range a then (P h.choose).submatrix e e else 0

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem padSectors_name (a : I ↪ Fin b) (e : Y ≃ X) (i : I) :
    padSectors P a e (a i) = (P i).submatrix e e := by
  have h : a i ∈ Set.range a := ⟨i,rfl⟩
  rw [padSectors,dite_eq_left h,a.injective h.choose_spec]

omit [DecidableEq X] [DecidableEq Y] in
theorem padSectors_orth (h : Conditional.Sectors P) (a : I ↪ Fin b) (e : Y ≃ X)
    (i j : Fin b) (hne : i ≠ j) : padSectors P a e i * padSectors P a e j = 0 := by
  by_cases hi : i ∈ Set.range a
  · by_cases hj : j ∈ Set.range a
    · obtain ⟨x,rfl⟩ := hi
      obtain ⟨y,rfl⟩ := hj
      rw [padSectors_name,padSectors_name,Matrix.submatrix_mul_equiv (P x) (P y) e e e,
        h.orth _ _ (fun hxy => hne (congrArg a hxy))]
      rfl
    · have hzero : padSectors P a e j = 0 := by rw [padSectors,dite_eq_right hj]
      rw [hzero,Matrix.mul_zero]
  · have hzero : padSectors P a e i = 0 := by rw [padSectors,dite_eq_right hi]
    rw [hzero,Matrix.zero_mul]

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem padSectors_hermitian (h : Conditional.Sectors P) (a : I ↪ Fin b) (e : Y ≃ X)
    (i : Fin b) : (padSectors P a e i)ᴴ = padSectors P a e i := by
  unfold padSectors
  split
  · rw [Matrix.conjTranspose_submatrix,h.adj]
  · rw [Matrix.conjTranspose_zero]

def OpenRows.numbered (T : OpenRows S U V P Q) (e : Y ≃ X) (a : I ↪ Fin b) (b' : J ↪ Fin b) :
    OpenRows S (placement U e) (placement V e) (padSectors P a e) (padSectors Q b' e) where
  labels := T.labels
  space := T.space
  control := T.control
  sectors := T.sectors
  code := T.code
  maps i := (T.maps i).submatrix (e.prodCongr e) (e.prodCongr e)
  physical := by
    have f := (Conditional.same T.control).parallel ((Conditional.dual_order (order V e)).parallel (order U e))
    have h := f.move T.physical
    rw [Conditional.control_move] at h
    exact h
  a i := a (T.a i)
  b i := b' (T.b i)
  transfer i hi := by
    obtain ⟨M,p,hM⟩ := T.transfer i (fun h => hi (h ▸ rfl))
    rw [padSectors_name,padSectors_name]
    exact ⟨M.submatrix e e,p,step_reindex e hM⟩

end Holant.Pauli.Route
