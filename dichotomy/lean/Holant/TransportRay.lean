import Holant.TransportJoint

/-! Canonical tests obtained by projecting point evaluations to joint eigenspaces. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Transport.System
open LinearMap Module
open scoped RealInnerProductSpace Classical

variable {C : Type} {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    (S : System E) {a b : C}

structure Ray (r x : E a) : Prop where
  ne : x ≠ 0
  joint : S.Joint x
  value : ∀ y, S.Same x y → ⟪x,y⟫ = ⟪r,y⟫

variable {S} {x y r t : E a}

theorem Joint.same (hy : S.Joint y) (hne : ⟪x,y⟫ ≠ 0) :
    S.Same x y := by
  intro P h
  obtain e|e := hy _ h
  · refine ⟨fun _ => e,fun hP => ?_⟩
    exact (hne (by rw [← hP,h.symmetric _ _,e]; simp)).elim
  · refine ⟨fun hP => ?_,fun _ => e⟩
    exact (hne (by rw [← e,← h.symmetric _ _,hP]; simp)).elim

theorem Ray.orthogonal (hx : S.Ray r x) (hy : S.Ray r y) (h : x ≠ y) :
    ⟪x,y⟫ = 0 := by
  by_contra hn
  have h' := hy.joint.same hn
  have h'' := hx.joint.same (by rwa [real_inner_comm])
  have hxx : S.Same x x := fun _ _ => ⟨id,id⟩
  have hyy : S.Same y y := fun _ _ => ⟨id,id⟩
  apply h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,inner_sub_left,inner_sub_left,hx.value _ hxx,hy.value _ h'',
    hx.value _ h',hy.value _ hyy,sub_self,sub_self,sub_self]

theorem Ray.map {T : E a →ₗ[ℝ] E b} {u : E b}
    (hx : S.Ray r x) (h : S.route T) (hn : T x ≠ 0)
    (match_eval : ∀ z : E b, ⟪r,adjoint T z⟫ = ⟪u,T (adjoint T z)⟫) :
    S.Ray u (T x) := by
  refine ⟨hn,hx.joint.map h,fun z hz => ?_⟩
  rw [← adjoint_inner_right,hx.value _ (Same.reverse h hx.joint hn hz),match_eval,
    Same.final h hz]

variable (S) (r)

theorem independent :
    LinearIndependent ℝ (fun x : {x // S.Ray r x} => x.1) := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun x => x.2.ne) ?_
  exact fun x y h => x.2.orthogonal y.2 (fun e => h (Subtype.ext e))

instance rayFinite : Finite {x // S.Ray r x} := (S.independent r).finite

instance rayFintype : Fintype {x // S.Ray r x} := Fintype.ofFinite _

theorem rays_card : Fintype.card {x // S.Ray r x} ≤ finrank ℝ (E a) :=
  (S.independent r).fintype_card_le_finrank

end Holant.Transport.System
