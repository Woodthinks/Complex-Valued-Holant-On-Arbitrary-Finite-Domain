import Framework.PolarBasis

/-! Clifford generators from a family of isoclinic planes. The
arithmetic Hurwitz--Radon bound is a separate classical input. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace Holant.Framework.Clifford
open Matrix Submodule Module Euclidean
variable {R : Type} [Fintype R] [DecidableEq R] {A B : Matrix R R ℝ}
variable {V : Submodule ℝ (Matrix R R ℝ)} {s : Finset (Matrix R R ℝ)}

theorem System.change (h : System s) (a : Ortho A) [DecidableEq (Matrix R R ℝ)] :
    System (s.image (Aᵀ * ·)) := by
  constructor
  · intro M m
    obtain ⟨B,b,rfl⟩ := Finset.mem_image.mp m
    have p : (Aᵀ*B)ᵀ*(Aᵀ*B) = 1 := by
      rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc A,a.right,one_mul,(h.norm B b).left]
    exact ⟨p,mul_eq_one_comm.mp p⟩
  · intro M m N n ne
    obtain ⟨B,b,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨C,c,rfl⟩ := Finset.mem_image.mp n
    unfold polar
    rw [transpose_mul,transpose_mul,transpose_transpose,mul_assoc,← mul_assoc A,a.right,one_mul,
      mul_assoc Cᵀ,← mul_assoc A,a.right,one_mul]
    exact h.pairs b c (fun e => ne (congrArg (Aᵀ*·) e))

theorem System.skew (h : System s) (i : 1 ∈ s) (a : A ∈ s) (n : A ≠ 1) :
    Aᵀ= -A ∧ A*A= -1 := by
  have e : polar A 1 = 0 := h.pairs a i n
  rw [polar,transpose_one,one_mul,mul_one] at e
  have t := eq_neg_of_add_eq_zero_left e
  have z := (h.norm _ a).left
  rw [t,neg_mul] at z
  exact ⟨t,by simpa using congrArg Neg.neg z⟩

theorem System.anticommute (h : System s) (i : 1 ∈ s) (a : A ∈ s) (n : A ≠ 1)
    (b : B ∈ s) (m : B ≠ 1) (ne : A ≠ B) : A*B= -(B*A) := by
  have e : polar A B = 0 := h.pairs a b ne
  rw [polar,(h.skew i a n).1,(h.skew i b m).1,neg_mul,neg_mul,← neg_add,neg_eq_zero] at e
  exact eq_neg_of_add_eq_zero_left e

theorem System.odd (h : System s) (i : 1 ∈ s) (odd : Odd (Fintype.card R)) :
    s = {1} := by
  ext A
  rw [Finset.mem_singleton]
  refine ⟨fun a => ?_,fun e => e.symm ▸ i⟩
  by_contra n
  have e := congrArg Matrix.det (h.skew i a n).1
  rw [det_transpose,det_neg,odd.neg_one_pow,neg_one_mul] at e
  have t := congrArg Matrix.det (h.norm A a).left
  rw [det_mul,det_transpose,det_one,show A.det = 0 by linarith,zero_mul] at t
  exact zero_ne_one t

variable [Nonempty R]

/-- Choose coordinates on the vertical half. The output consists of a
basis including the identity, with cardinality equal to the dimension.
The remaining matrices satisfy the Clifford relations above. -/
theorem generators (h : PolarSpace V) (ne : V ≠ ⊥) :
    ∃ A : Matrix R R ℝ, Ortho A ∧ ∃ s : Finset (Matrix R R ℝ),
      System s ∧ 1 ∈ s ∧ s.card = finrank ℝ V ∧
      span ℝ (s : Set (Matrix R R ℝ))=V.map (LinearMap.mulLeft ℝ Aᵀ) := by
  classical
  obtain ⟨b,B,e⟩ := orthogonal_system V h
  have pos : b.Nonempty := by
    by_contra! he
    simp [he] at e
    exact ne e.symm
  obtain ⟨A,a⟩ := pos
  have o := B.norm A a
  refine ⟨A,o,b.image (Aᵀ * ·),B.change o,Finset.mem_image.mpr ⟨A,a,o.left⟩,?_,?_⟩
  · have inj : Function.Injective (Aᵀ * ·) := fun C D k => by
      have r := congrArg (A*·) k
      simpa only [← mul_assoc,o.right,one_mul] using r
    rw [Finset.card_image_of_injective _ inj,← e,finrank_span_finset_eq_card B.independent]
  · rw [← e,map_span,Finset.coe_image]
    rfl

theorem odd_scalar (h : PolarSpace V) (ne : V ≠ ⊥) (odd : Odd (Fintype.card R)) :
    ∃ A : Matrix R R ℝ, Ortho A ∧ ∀ M ∈ V, Scalar (Aᵀ*M) := by
  obtain ⟨A,a,s,g,i,_,e⟩ := generators h ne
  rw [g.odd i odd,Finset.coe_singleton] at e
  refine ⟨A,a,fun M m => ?_⟩
  have k : Aᵀ*M ∈ span ℝ ({1} : Set (Matrix R R ℝ)) := by
    rw [e]; exact ⟨M,m,rfl⟩
  obtain ⟨c,t⟩ := mem_span_singleton.mp k
  exact ⟨_,t.symm⟩

end Holant.Framework.Clifford
