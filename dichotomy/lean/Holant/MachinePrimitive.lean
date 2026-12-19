import Holant.Residues

/-! A factor of a squarefree quotient can be named by its primitive
idempotent. Its field operations can then be performed in the quotient
without computing a polynomial factorization. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Residues

def Primitive {R : Type} [CommRing R] (e : R) : Prop :=
  e ≠ 0 ∧ e * e = e ∧ ∀ x : R, e * x = x → x * x = x → x = 0 ∨ x = e

variable {K : Type} [Field K] [DecidableEq K] [Finite K] {g : Polynomial K}
variable (s : Squarefree g)

def embed (q : Factor g) (x : AdjoinRoot q.val) : AdjoinRoot g :=
  (decompose s).symm (Pi.single q x)

theorem project_embed (q r : Factor g) (x : AdjoinRoot q.val) :
    project r (embed s q x) = (Pi.single q x : ∀ i : Factor g, AdjoinRoot i.val) r :=
  congrFun ((decompose s).apply_symm_apply (Pi.single q x)) r

@[simp] theorem project_self (q : Factor g) (x : AdjoinRoot q.val) :
    project q (embed s q x) = x := by rw [project_embed,Pi.single_eq_same]

theorem project_other {q r : Factor g} (h : r ≠ q) (x : AdjoinRoot q.val) :
    project r (embed s q x) = 0 := by rw [project_embed,Pi.single_eq_of_ne h]

theorem embed_add (q : Factor g) (x y : AdjoinRoot q.val) :
    embed s q (x + y) = embed s q x + embed s q y := by
  apply Residues.ext s
  intro r
  by_cases h : r = q
  · subst r; simp
  · simp [project_other s h]

theorem embed_mul (q : Factor g) (x y : AdjoinRoot q.val) :
    embed s q (x * y) = embed s q x * embed s q y := by
  apply Residues.ext s
  intro r
  by_cases h : r = q
  · subst r; simp
  · simp [project_other s h]

@[simp] theorem embed_zero (q : Factor g) : embed s q 0 = 0 := by
  apply Residues.ext s
  intro r
  by_cases h : r = q
  · subst r; simp
  · simp [project_other s h]

theorem embed_project (q : Factor g) (x : AdjoinRoot g) :
    embed s q (project q x) = embed s q 1 * x := by
  apply Residues.ext s
  intro r
  by_cases h : r = q
  · subst r; simp
  · simp [project_other s h]

theorem reassemble (x : AdjoinRoot g) : (∑ q : Factor g, embed s q (project q x)) = x := by
  apply Residues.ext s
  intro r
  rw [map_sum,Fintype.sum_eq_single r]
  · exact project_self _ _ _
  · exact fun q h => project_other s (Ne.symm h) _

theorem embed_ne_zero (q : Factor g) : embed s q 1 ≠ 0 := by
  let : IsDomain (AdjoinRoot q.val) := (factor_field q).isDomain
  intro h
  have e := congrArg (project q) h
  rw [project_self,map_zero] at e
  exact one_ne_zero e

theorem embed_primitive (q : Factor g) : Primitive (embed s q 1) := by
  let : IsDomain (AdjoinRoot q.val) := (factor_field q).isDomain
  refine ⟨embed_ne_zero _ _,by rw [← embed_mul,one_mul],?_⟩
  intro x hx hi
  have ex := (embed_project s q x).trans hx
  by_cases h : project q x = 0
  · left
    exact ex.symm.trans (by rw [h,embed_zero])
  · right
    have ht : project q x = 1 :=
      mul_left_cancel₀ h (by rw [← map_mul,hi,mul_one])
    exact ex.symm.trans (by rw [ht])

theorem primitive_repr (e : AdjoinRoot g) (h : Primitive e) :
    ∃ q : Factor g, embed s q 1 = e := by
  obtain ⟨q,hq⟩ : ∃ q : Factor g, project q e ≠ 0 := by
    by_contra! hn
    exact h.1 (Residues.ext s (fun r => by rw [hn,map_zero]))
  let : IsDomain (AdjoinRoot q.val) := (factor_field q).isDomain
  have t : project q e = 1 :=
    mul_left_cancel₀ hq (by rw [← map_mul,h.2.1,mul_one])
  have ex : e * embed s q 1 = embed s q 1 := by
    rw [mul_comm,← embed_project,t]
  exact ⟨q,(h.2.2 _ ex (embed_primitive s q).2.1).resolve_left (embed_ne_zero _ _)⟩

def factors : Factor g ≃ {e : AdjoinRoot g // Primitive e} := by
  refine Equiv.ofBijective (fun q => ⟨embed s q 1,embed_primitive s q⟩) ⟨?_,?_⟩
  · intro q r h
    by_contra hr
    let : IsDomain (AdjoinRoot q.val) := (factor_field q).isDomain
    have x : project q (embed s q 1) = project q (embed s r 1) :=
      congrArg (project q) (congrArg Subtype.val h)
    rw [project_self,project_other s hr] at x
    exact one_ne_zero x
  · intro e
    obtain ⟨q,hq⟩ := primitive_repr s e.val e.property
    exact ⟨q,Subtype.ext hq⟩

def fibre (q : Factor g) : AdjoinRoot q.val ≃ {x : AdjoinRoot g // embed s q 1 * x = x} where
  toFun x := ⟨embed s q x,by rw [← embed_mul,one_mul]⟩
  invFun x := project q x.val
  left_inv := project_self _ _
  right_inv x := Subtype.ext ((embed_project _ _ x.val).trans x.property)

end Holant.Oracle.Modular
