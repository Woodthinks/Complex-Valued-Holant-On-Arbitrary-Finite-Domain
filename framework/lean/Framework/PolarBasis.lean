import Framework.GraphPlanes

/-! Gram--Schmidt in a conformal matrix space. Orthogonality is
expressed by the vanishing of the polarized matrix product. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework.Clifford
open Matrix Submodule Module Euclidean
variable {R : Type} [Fintype R] [DecidableEq R] {A B : Matrix R R ℝ}
variable {V : Submodule ℝ (Matrix R R ℝ)}

omit [DecidableEq R] in
def form (A : Matrix R R ℝ) : Matrix R R ℝ →ₗ[ℝ] Matrix R R ℝ where
  toFun B := polar A B
  map_add' X Y := by unfold polar; rw [transpose_add,add_mul,mul_add,add_add_add_comm]
  map_smul' c X := by
    change polar A (c • X)=c • polar A X
    unfold polar
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_add]

def PolarSpace (V : Submodule ℝ (Matrix R R ℝ)) :=
  ∀ A ∈ V, ∀ B ∈ V, Scalar (polar A B)

structure System (s : Finset (Matrix R R ℝ)) : Prop where
  norm : ∀ A ∈ s, Ortho A
  pairs : (s : Set (Matrix R R ℝ)).Pairwise (fun A B => polar A B = 0)

theorem form_self (a : Ortho A) : form A A=(2 : ℝ) • (1 : Matrix R R ℝ) := by
  change Aᵀ*A + Aᵀ*A = _
  rw [a.left,two_smul]

theorem perp_span (h : PolarSpace V) (m : A ∈ V) (a : Ortho A) :
    (ℝ ∙ A) ⊔ (V ⊓ (form A).ker) = V := by
  apply le_antisymm (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr m)) inf_le_left)
  intro B b
  obtain ⟨t,e⟩ := h A m B b
  have v := V.smul_mem (t/2) m
  refine Submodule.mem_sup.mpr ⟨(t/2) • A,smul_mem _ _ (mem_span_singleton_self _),
    B-(t/2) • A,⟨V.sub_mem b v,?_⟩,by abel⟩
  have eq : form A B=t • (1 : Matrix R R ℝ) := e
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_smul,eq,form_self a,smul_smul,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),sub_self]

variable [Nonempty R]

theorem self_ne (a : Ortho A) : form A A ≠ 0 := by
  rw [form_self a]
  exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) one_ne_zero

theorem System.independent {s : Finset (Matrix R R ℝ)} (h : System s) :
    LinearIndepOn ℝ id (s : Set (Matrix R R ℝ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g e i
  change ∑ x : ↥(s : Set (Matrix R R ℝ)), g x • x.val = 0 at e
  have k := congrArg (form i.val) e
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at k
  · rw [map_smul] at k
    exact (smul_eq_zero.mp k).resolve_right (self_ne (h.norm i.val i.property))
  · intro j _ ne
    rw [map_smul]
    have z : form i.val j.val=0 := h.pairs i.property j.property
      (fun e => ne (Subtype.ext e.symm))
    rw [z,smul_zero]

theorem orthogonal_system (V : Submodule ℝ (Matrix R R ℝ)) (h : PolarSpace V) :
    ∃ s : Finset (Matrix R R ℝ), System s ∧ span ℝ (s : Set (Matrix R R ℝ))=V := by
  classical
  induction n : finrank ℝ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases z : V=⊥
    · exact ⟨∅,⟨by simp,by simp⟩,by simp [z]⟩
    obtain ⟨B,m,b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    obtain ⟨c,_,o⟩ := (of_polar (h B m B m)).norm b
    let A := c • B
    have a : A ∈ V := V.smul_mem _ m
    let W := V ⊓ (form A).ker
    have lt : W < V := lt_of_le_not_ge inf_le_left
      (fun e => self_ne o (LinearMap.mem_ker.mp (e a).2))
    have hw : PolarSpace W := fun M t N u => h M t.1 N u.1
    obtain ⟨s,k,l⟩ := ih (finrank ℝ W) (by
      rw [← n]; exact Submodule.finrank_lt_finrank_of_lt lt) W hw rfl
    have sw (M) (m : M ∈ s) : M ∈ W := l ▸ subset_span (show M ∈ (s : Set _) from m)
    refine ⟨insert A s,⟨?_,?_⟩,?_⟩
    · intro M hM
      rcases Finset.mem_insert.mp hM with rfl|p
      · exact o
      exact k.norm M p
    · rw [Finset.coe_insert,Set.pairwise_insert]
      refine ⟨k.pairs,fun M m _ => ?_⟩
      have u : polar A M=0 := LinearMap.mem_ker.mp (sw M m).2
      exact ⟨u,(add_comm _ _).trans u⟩
    · rw [Finset.coe_insert,span_insert,l]
      exact perp_span h a o

end Holant.Framework.Clifford
