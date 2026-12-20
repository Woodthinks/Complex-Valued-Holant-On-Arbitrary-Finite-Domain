import Holant.ChannelFlagOrderExtension
import Holant.ResidueNativePrimalFactors
set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place
open Channel Channel.Filtration.ReplayOp
open scoped Classical
variable {K : Type} [Field K] {v : Place K}

/-- Specialization of one coefficient, with the integral representative explicit. -/
def ReadsScalar (v : Place K) (z : ℂ) (a : K) : Prop :=
  ∃ u : v.A, v.A.subtype u = z ∧ v.reduce u = a

namespace ReadsScalar
variable {z w : ℂ} {a b : K}

theorem self (v : Place K) (u : v.A) : v.ReadsScalar (v.A.subtype u) (v.reduce u) :=
  ⟨u,rfl,rfl⟩

theorem one (v : Place K) : v.ReadsScalar 1 1 := ⟨1,map_one _,map_one _⟩

theorem zero (v : Place K) : v.ReadsScalar 0 0 := ⟨0,map_zero _,map_zero _⟩

theorem functional (h : v.ReadsScalar z a) (g : v.ReadsScalar z b) : a = b := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  exact congrArg _ (v.A.subtype_injective (hx.trans hy.symm))

theorem add (h : v.ReadsScalar z a) (g : v.ReadsScalar w b) : v.ReadsScalar (z+w) (a+b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x+y,map_add _ _ _,map_add _ _ _⟩

theorem mul (h : v.ReadsScalar z a) (g : v.ReadsScalar w b) : v.ReadsScalar (z*w) (a*b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x*y,map_mul _ _ _,map_mul _ _ _⟩

theorem neg (h : v.ReadsScalar z a) : v.ReadsScalar (-z) (-a) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨-x,map_neg _ _,map_neg _ _⟩

theorem sub (h : v.ReadsScalar z a) (g : v.ReadsScalar w b) : v.ReadsScalar (z-w) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem inv (h : v.ReadsScalar z a) (ha : a ≠ 0) : v.ReadsScalar z⁻¹ a⁻¹ := by
  obtain ⟨x,rfl,rfl⟩ := h
  have unit : IsUnit x := by
    by_contra bad
    exact ha (v.vanish x ((IsLocalRing.mem_maximalIdeal x).mpr bad))
  obtain ⟨u,rfl⟩ := unit
  refine ⟨(u⁻¹).val,?_,?_⟩
  · exact map_units_inv v.A.subtype u
  · exact map_units_inv v.reduce u

theorem div (h : v.ReadsScalar z a) (g : v.ReadsScalar w b) (hb : b ≠ 0) :
    v.ReadsScalar (z/w) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hb)

theorem nonzero (h : v.ReadsScalar z a) (ha : a ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact ha (h.functional (zero _))

theorem exists_of_good (h : Good v z) : ∃ a : K, a ≠ 0 ∧ v.ReadsScalar z a := by
  let u := v.unitLift h
  exact ⟨v.reduce u.val,(u.isUnit.map v.reduce).ne_zero,u.val,rfl,rfl⟩

theorem sq_mem (h : z^2 ∈ v.A) : z ∈ v.A := by
  apply (v.A.valuation_le_one_iff _).mp
  have e := (v.A.valuation_le_one_iff _).mpr h
  rw [map_pow] at e
  by_contra! big
  exact not_lt_of_ge e (one_lt_pow₀ big (by decide : (2 : ℕ) ≠ 0))

theorem prod {ι : Type} (s : Finset ι) {u : ι → ℂ} {r : ι → K}
    (h : ∀ i ∈ s,v.ReadsScalar (u i) (r i)) :
    v.ReadsScalar (∏ i ∈ s,u i) (∏ i ∈ s,r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one v
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end ReadsScalar

end Holant.Descent.Place
