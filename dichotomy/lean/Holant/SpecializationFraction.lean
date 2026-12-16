import Holant.Specialization

/-! Extending an approximation through a simple field extension.
Equality on polynomial relations is enough, since a nonzero denominator
has nonzero limit and can be cancelled in the sequence germ. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Polynomial IntermediateField Filter
open scoped IntermediateField

variable {K : Type} [Field K] [Algebra K ℝ] {x : ℝ} {u : Seq}

structure Extension (K : Type) [Field K] [Algebra K ℝ] (x : ℝ) (u : Seq) where
  base : K →+* Seq
  approx : ∀ c : K, Approx (algebraMap K ℝ c) (base c)
  limit : Approx x u
  relation : ∀ p : K[X], aeval x p = 0 → p.eval₂ base u = 0

namespace Extension
variable (E : Extension K x u)

def applyPoly := Polynomial.eval₂RingHom E.base u

theorem poly (p : K[X]) : Approx (aeval x p) (E.applyPoly p) :=
  Approx.eval _ _ E.approx E.limit p

def Rep (z : ℝ) (y : Seq) :=
  ∃ p q : K[X], aeval x q ≠ 0 ∧ aeval x p = aeval x q * z ∧
    E.applyPoly p = E.applyPoly q * y

theorem exists_rep (z : K⟮x⟯) : ∃ y, E.Rep z y := by
  obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff (F := K) (α := x) (z : ℝ)).mp z.property
  by_cases h : aeval x q = 0
  · refine ⟨0,0,1,by simp,?_,by simp⟩
    simp [hpq,h]
  refine ⟨(E.applyPoly q)⁻¹ * E.applyPoly p,p,q,h,?_,?_⟩
  · rw [hpq,mul_div_cancel₀ _ h]
  · rw [← mul_assoc,(E.poly q).unit h,one_mul]

theorem unique {z : ℝ} {y w : Seq} (a : E.Rep z y) (b : E.Rep z w) : y = w := by
  obtain ⟨p,q,hq,ep,fp⟩ := a
  obtain ⟨s,t,ht,es,fs⟩ := b
  have h : E.applyPoly (t*p-q*s) = 0 := by
    apply E.relation
    rw [map_sub,map_mul,map_mul,ep,es,sub_eq_zero]
    ac_rfl
  rw [map_sub,map_mul,map_mul,fp,fs,sub_eq_zero,mul_left_comm] at h
  exact (E.poly t).cancel ht ((E.poly q).cancel hq h)

theorem approx_rep {z : ℝ} {y : Seq} (a : E.Rep z y) : Approx z y := by
  obtain ⟨p,q,hq,ep,fp⟩ := a
  have h := ((E.poly q).inv hq).mul (E.poly p)
  rw [ep,fp,← mul_assoc,inv_mul_cancel₀ hq,one_mul,← mul_assoc,mul_comm _ (E.applyPoly q),
    (E.poly q).unit hq,one_mul] at h
  exact h

def val (z : K⟮x⟯) := Classical.choose (E.exists_rep z)

theorem represents (z : K⟮x⟯) : E.Rep z (E.val z) := Classical.choose_spec (E.exists_rep z)

theorem val_add (a b : K⟮x⟯) : E.val (a+b) = E.val a + E.val b := by
  apply E.unique (E.represents _)
  obtain ⟨p,q,hq,ep,fp⟩ := E.represents a
  obtain ⟨s,t,ht,es,fs⟩ := E.represents b
  refine ⟨p*t+q*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · change _ = _ * ((a:ℝ)+b)
    rw [map_add,map_mul,map_mul,map_mul,ep,es]
    ring
  · rw [map_add,map_mul,map_mul,map_mul,fp,fs]
    ring

theorem val_mul (a b : K⟮x⟯) : E.val (a*b) = E.val a * E.val b := by
  apply E.unique (E.represents _)
  obtain ⟨p,q,hq,ep,fp⟩ := E.represents a
  obtain ⟨s,t,ht,es,fs⟩ := E.represents b
  refine ⟨p*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · change _ = _ * ((a:ℝ)*b)
    rw [map_mul,map_mul,ep,es]
    ac_rfl
  · rw [map_mul,map_mul,fp,fs]
    ac_rfl

def hom : K⟮x⟯ →+* Seq where
  toFun := E.val
  map_one' := E.unique (E.represents _) ⟨1,1,by simp,by simp,by simp⟩
  map_zero' := E.unique (E.represents _) ⟨0,1,by simp,by simp,by simp⟩
  map_add' := E.val_add
  map_mul' := E.val_mul

theorem hom_approx (a : K⟮x⟯) : Approx a (E.hom a) := E.approx_rep (E.represents a)

end Extension
end Holant.Specialization
