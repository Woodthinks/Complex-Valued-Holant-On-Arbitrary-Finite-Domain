import Holant.MachineMatrixUnits
import Holant.ResidueMatrixFrame
import Holant.ResidueIdempotent

/-! Combine two commuting systems of matrix units on one physical
sector. The combined system has one matrix index for each pair of slot
coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart
open Matrix
open scoped Classical Kronecker

variable {K D A B : Type} [Field K] [Fintype D] [DecidableEq D] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

structure SimpleUnits (U : A → A → Matrix D D K) : Prop where
  mul : ∀ a b c d,U a b * U c d = if b = c then U a d else 0
  one : ∑ a,U a a = 1

namespace SimpleUnits

variable {U : A → A → Matrix D D K} {V : B → B → Matrix D D K}

def empty : Unit → Unit → Matrix D D K := fun _ _ => 1

theorem empty_units : SimpleUnits (empty (D:=D) (K:=K)) where
  mul := by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; simp [empty]
  one := by simp [empty]

theorem rename {C : Type} [Fintype C] [DecidableEq C] (u : SimpleUnits U) (e : C ≃ A) :
    SimpleUnits (fun a b => U (e a) (e b)) where
  mul a b c d := by
    rw [u.mul]
    by_cases h : b = c <;> simp [h,e.injective.eq_iff]
  one := by
    exact (e.sum_comp (fun a => U a a)).trans u.one

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem normalized_rename {C : Type} [Fintype C] [DecidableEq C]
    (e : C ≃ A) (m : ℕ) :
    Pieces.normalized (fun _ : Unit => fun a b => U (e a) (e b)) (fun _ => m) =
      Pieces.normalized (fun _ : Unit => U) (fun _ => m) := by
  unfold Pieces.normalized Pieces.part
  simp only [Fintype.sum_unique]
  congr 1
  calc
    _ = ∑ a : C,∑ b : A,U (e a) b ⊗ₖ U b (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact e.sum_comp (fun b => U (e a) b ⊗ₖ U b (e a))
    _ = _ := e.sum_comp (fun a => ∑ b : A,U a b ⊗ₖ U b a)

omit [DecidableEq D] in
private theorem positive_rank {M : Matrix D D K} (h : M ≠ 0) : 0 < M.rank := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let W := M.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have det : W.det ≠ 0 := by simpa [W,Matrix.det_fin_one] using hj
  have rank : W.rank = 1 := by rw [Matrix.rank_of_det_ne_zero det,Fintype.card_fin]
  have le : W.rank ≤ M.rank := Matrix.rank_submatrix_le M _ _
  rw [rank] at le
  exact le

theorem pieces_of_units [Nonempty D] (u : SimpleUnits U) (anchor : A)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ m : ℕ,Pieces (fun _ : Unit => U) (fun _ => m) := by
  have anchor_live : U anchor anchor ≠ 0 := by
    intro z
    have diag (a : A) : U a a = 0 := by
      have col := (u.mul a anchor anchor anchor).trans (ite_eq_left rfl)
      rw [z,Matrix.mul_zero] at col
      rw [← (u.mul a anchor anchor a).trans (ite_eq_left rfl),← col,Matrix.zero_mul]
    have h := u.one
    simp only [diag,Finset.sum_const_zero] at h
    exact (one_ne_zero : (1 : Matrix D D K) ≠ 0) h.symm
  let m := (U anchor anchor).rank
  have munit : (m : K) ≠ 0 :=
    characteristic m (positive_rank anchor_live) (Matrix.rank_le_card_width _)
  have trace_diag : (U anchor anchor).trace = (m : K) := by
    apply idempotent_trace
    exact (u.mul anchor anchor anchor anchor).trans (ite_eq_left rfl)
  refine ⟨m,⟨fun _ => u.mul,?_,?_,fun _ => munit⟩⟩
  · intro i j ne
    exact (ne (Subsingleton.elim i j)).elim
  · intro _ a b
    by_cases eq : a = b
    · subst b
      rw [ite_eq_left rfl,← trace_diag]
      have l := (u.mul a anchor anchor a).trans (ite_eq_left rfl)
      have r := (u.mul anchor a a anchor).trans (ite_eq_left rfl)
      rw [← l,← r,Matrix.trace_mul_comm]
    · rw [ite_eq_right eq]
      apply (Matrix.isNilpotent_trace_of_isNilpotent _).eq_zero
      refine ⟨2,?_⟩
      rw [pow_two]
      exact (u.mul a b a b).trans (ite_eq_right (Ne.symm eq))

/-- A single matrix-unit block spanning a unital algebra contains the
ambient identity as the sum of its diagonal units. -/
theorem of_spanning_pieces (m : ℕ) (units : Pieces (fun _ : Unit => U) (fun _ => m))
    (one : (1 : Matrix D D K) ∈ Space (Pieces.entries (fun _ : Unit => U))) : SimpleUnits U := by
  refine ⟨fun a b c d => units.unit () a b c d,?_⟩
  let P := ∑ a,U a a
  have fixes (M : Matrix D D K) (hm : M ∈ Space (Pieces.entries (fun _ : Unit => U))) :
      P * M = M := by
    unfold Space at hm
    induction hm using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨⟨⟨⟩,a,b⟩,rfl⟩ := hM
      change (∑ c,U c c) * U a b = U a b
      rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · exact (units.unit () a a a b).trans (ite_eq_left rfl)
      · intro c _ ne
        exact (units.unit () c c a b).trans (ite_eq_right ne)
    | zero => simp
    | add M N _ _ hM hN => rw [Matrix.mul_add,hM,hN]
    | smul c M _ hM => rw [Matrix.mul_smul,hM]
  have h := fixes 1 one
  simpa only [Matrix.mul_one,P] using h

def product (U : A → A → Matrix D D K) (V : B → B → Matrix D D K)
    (a b : A × B) : Matrix D D K := U a.1 b.1 * V a.2 b.2

omit [DecidableEq D] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem product_commute {C : Type} (W : C → C → Matrix D D K)
    (uw : ∀ a b c d,Commute (U a b) (W c d))
    (vw : ∀ a b c d,Commute (V a b) (W c d)) :
    ∀ a b c d,Commute (product U V a b) (W c d) := by
  intro a b c d
  exact (uw a.1 b.1 c d).mul_left (vw a.2 b.2 c d)

theorem product_units (u : SimpleUnits U) (v : SimpleUnits V)
    (commute : ∀ a b c d, Commute (U a b) (V c d)) :
    SimpleUnits (product U V) where
  mul := by
    rintro ⟨a,a'⟩ ⟨b,b'⟩ ⟨c,c'⟩ ⟨d,d'⟩
    change (U a b * V a' b') * (U c d * V c' d') =
      if (b,b') = (c,c') then U a d * V a' d' else 0
    rw [show (U a b * V a' b') * (U c d * V c' d') =
      (U a b * U c d) * (V a' b' * V c' d') from by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (V a' b'),← (commute c d a' b').eq,
          Matrix.mul_assoc,← Matrix.mul_assoc]]
    rw [u.mul,v.mul]
    by_cases x : b = c <;> by_cases y : b' = c' <;> simp [x,y]
  one := by
    rw [Fintype.sum_prod_type]
    simp only [product,← Matrix.mul_sum,← Matrix.sum_mul,v.one,u.one,Matrix.one_mul]

theorem product_units_pieces [Nonempty D] (u : SimpleUnits U) (v : SimpleUnits V)
    (commute : ∀ a b c d, Commute (U a b) (V c d)) (a₀ : A) (b₀ : B)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ m : ℕ,Pieces (fun _ : Unit => product U V) (fun _ => m) :=
  (u.product_units v commute).pieces_of_units (a₀,b₀) characteristic

theorem product_left_axis (v : SimpleUnits V) (a b : A) :
    (∑ x : A × B, if x.1 = a then product U V x (b,x.2) else 0) = U a b := by
  rw [Fintype.sum_prod_type]
  simp only [product]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp only [ite_true,← Matrix.mul_sum,v.one,Matrix.mul_one]
  · intro c _ ne
    simp [ne]

theorem product_right_axis (u : SimpleUnits U) (a b : B) :
    (∑ x : A × B, if x.2 = a then product U V x (x.1,b) else 0) = V a b := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [product]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp only [ite_true,← Matrix.sum_mul,u.one,Matrix.one_mul]
  · intro c _ ne
    simp [ne]

/-- The trace condition supplies the spectator multiplicity for the
combined block and makes it directly usable by the intrinsic projector
library. -/
theorem product_pieces (u : SimpleUnits U) (v : SimpleUnits V)
    (commute : ∀ a b c d, Commute (U a b) (V c d))
    (m : ℕ) (good : (m : K) ≠ 0)
    (trace : ∀ a b : A × B, (product U V a b).trace = if a = b then (m : K) else 0) :
    Pieces (fun _ : Unit => product U V) (fun _ => m) := by
  have p := u.product_units v commute
  refine ⟨fun _ => p.mul,?_,fun _ => trace,fun _ => good⟩
  intro i j h
  exact (h (Subsingleton.elim i j)).elim

/-- A combined system acts on a tensor product of the two slot
alphabets and one spectator space. -/
theorem product_frame (u : SimpleUnits U) (v : SimpleUnits V)
    (commute : ∀ a b c d, Commute (U a b) (V c d))
    (m : ℕ) (good : (m : K) ≠ 0)
    (trace : ∀ a b : A × B, (product U V a b).trace = if a = b then (m : K) else 0)
    (a₀ : A) (b₀ : B) :
    ∃ (E : Matrix D ((A × B) × Fin (product U V (a₀,b₀) (a₀,b₀)).rank) K)
      (F : Matrix ((A × B) × Fin (product U V (a₀,b₀) (a₀,b₀)).rank) D K),
      Frame (1 : Matrix D D K) (fun t : (A × B) × (A × B) => product U V t.1 t.2) E F
        (fun t => Matrix.single t.1 t.2 1) := by
  let _ : Fintype Unit := inferInstance
  have p := u.product_pieces v commute m good trace
  obtain ⟨E,F,h⟩ := p.tensor_frame () (a₀,b₀)
  have block : Pieces.block (fun _ : Unit => product U V) () = 1 := by
    change (∑ t : A × B,product U V t t) = 1
    exact (u.product_units v commute).one
  rw [block] at h
  exact ⟨E,F,h⟩

theorem product_frame_of_units [Nonempty D] (u : SimpleUnits U) (v : SimpleUnits V)
    (commute : ∀ a b c d, Commute (U a b) (V c d))
    (a₀ : A) (b₀ : B)
    (characteristic : ∀ n : ℕ,0 < n → n ≤ Fintype.card D → (n : K) ≠ 0) :
    ∃ (E : Matrix D ((A × B) × Fin (product U V (a₀,b₀) (a₀,b₀)).rank) K)
      (F : Matrix ((A × B) × Fin (product U V (a₀,b₀) (a₀,b₀)).rank) D K),
      Frame (1 : Matrix D D K) (fun t : (A × B) × (A × B) => product U V t.1 t.2) E F
        (fun t => Matrix.single t.1 t.2 1) := by
  obtain ⟨m,pieces⟩ := u.product_units_pieces v commute a₀ b₀ characteristic
  apply product_frame u v commute m (pieces.good ())
  exact pieces.trace ()

end SimpleUnits
end Holant.Oracle.Chart
