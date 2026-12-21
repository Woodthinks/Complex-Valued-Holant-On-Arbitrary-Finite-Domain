import Framework.OrderTwo
import Framework.Cone

/-! The order-two subcase is selected by the actual invertible directions,
even if singular operations occur elsewhere in the monoid. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Involution
open Matrix Holant.Structure
variable {D : Type} [Fintype D] [DecidableEq D] {J : Matrix D D ℂ}

theorem Normal.transpose (h : Normal J) : Jᵀ = J := by
  obtain ⟨r,s,_,_,_,X,Y,_,_,_,e,f,g⟩ := h
  have ee : J = X*Xᵀ - Y*Yᵀ := by
    have t := congrArg (J * ·) e
    rw [Matrix.mul_one,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,f,g,Matrix.neg_mul] at t
    exact t.symm
  rw [ee,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose]

theorem Hyperbolic.transpose (h : Hyperbolic J) : Jᵀ = -J := by
  obtain ⟨r,_,_,X,Y,_,_,_,_,e,f,g⟩ := h
  have ee : J = X*Yᵀ - Y*Xᵀ := by
    have t := congrArg (J * ·) e
    rw [Matrix.mul_one,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,f,g,Matrix.neg_mul] at t
    exact t.symm
  rw [ee,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,
    neg_sub]

theorem exclusive [Nonempty D] (sq : J*J=1) (h : Normal J) (g : Hyperbolic J) : False := by
  have e : J = -J := h.transpose.symm.trans g.transpose
  have z : (2:ℂ) • J = 0 := by rw [two_smul,← sub_neg_eq_add,← e,sub_self]
  have f := (smul_eq_zero.mp z).resolve_left (by norm_num)
  rw [f,zero_mul] at sq
  exact zero_ne_one sq

theorem classify (S : Submonoid (Matrix D D ℂ)) (closed : ∀ X ∈ S, Xᵀ ∈ S)
    (h : J ∈ S) (unit : IsUnit J)
    (ne : scalarOrbit (1 : Matrix D D ℂ) ≠ scalarOrbit J)
    (two : Rows.directions S ⊆ {scalarOrbit 1,scalarOrbit J}) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • J)*(c • J) = 1 ∧ (Normal (c • J) ∨ Hyperbolic (c • J)) := by
  have both (X : Matrix D D ℂ) (mem : X ∈ S) (u : IsUnit X) :
      (∃ c : ℂ, c ≠ 0 ∧ X=c • (1 : Matrix D D ℂ)) ∨ (∃ c : ℂ, c ≠ 0 ∧ X=c • J) := by
    have e := two (show scalarOrbit X ∈ Rows.directions S from ⟨X,⟨mem,u⟩,rfl⟩)
    rcases Set.mem_insert_iff.mp e with k|k
    · obtain ⟨a,b,c⟩ := scalarOrbit_eq_iff.mp k.symm
      exact Or.inl ⟨a,b,c.symm⟩
    · obtain ⟨a,b,c⟩ := scalarOrbit_eq_iff.mp (Set.mem_singleton_iff.mp k).symm
      exact Or.inr ⟨a,b,c.symm⟩
  have tt : ∃ t : ℂ, Jᵀ=t • J := by
    rcases both _ (closed _ h) ((isUnit_transpose _).mpr unit) with ⟨c,hc,e⟩|⟨c,_,e⟩
    · apply False.elim
      apply ne
      apply scalarOrbit_eq_iff.mpr
      exact ⟨c,hc,by rw [← transpose_transpose J,e,transpose_smul,transpose_one]⟩
    · exact ⟨c,e⟩
  rcases both _ (S.mul_mem h h) (unit.mul unit) with ⟨a,ha,sq⟩|⟨a,ha,sq⟩
  · obtain ⟨u,hu,e,t⟩ := normalize a ha sq tt
    refine ⟨u,hu,e,alternatives e ?_ ?_ t⟩
    · intro q
      exact ne (scalarOrbit_eq_iff.mpr ⟨u⁻¹,inv_ne_zero hu,by rw [← q,inv_smul_smul₀ hu]⟩)
    · intro q
      exact ne (scalarOrbit_eq_iff.mpr ⟨-u⁻¹,neg_ne_zero.mpr (inv_ne_zero hu),by
        rw [neg_smul,← smul_neg,← q,inv_smul_smul₀ hu]⟩)
  · exfalso
    exact ne (scalarOrbit_eq_iff.mpr
      ⟨a,ha,unit.mul_left_cancel (by rw [Matrix.mul_smul,Matrix.mul_one,sq])⟩)

end Holant.Framework.Involution
