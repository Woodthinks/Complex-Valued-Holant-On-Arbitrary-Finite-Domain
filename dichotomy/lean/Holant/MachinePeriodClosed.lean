import Holant.MachinePeriod

/-!
# Algebraic closure of the bounded-period residue field

The images of the bounded-period sequences in any field form an
algebraically closed subfield when every component is algebraically
closed. Lift a monic polynomial to a monic polynomial of the same
degree and take a root in each component. A common period for the
coefficients multiplied by the factorial of the degree works for roots.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Period
open Polynomial

variable {I : Type} {Ω : I → Type} [∀ i, Field (Ω i)] {R : Type} [Field R]
variable (F : ∀ i, Ω i →+* Ω i) (u : (∀ i, Ω i) →+* R)

theorem inverse (a : ring F) : ∃ b : ring F, u b.val = (u a.val)⁻¹ := by
  by_cases h : u a.val = 0
  · exact ⟨0, by rw [h,inv_zero]; exact map_zero u⟩
  obtain ⟨m,hm,g⟩ := a.property
  let b : ring F := ⟨a.val⁻¹,m,hm,fun i => by rw [Pi.inv_apply,map_inv₀,g]⟩
  have e : a.val * b.val * a.val = a.val := by
    ext i
    change a.val i * (a.val i)⁻¹ * a.val i = a.val i
    by_cases h' : a.val i = 0
    · simp [h']
    · rw [mul_inv_cancel₀ h',one_mul]
  have k : u a.val * u b.val = 1 := (mul_right_cancel₀ h)
    (by rw [← map_mul,← map_mul,e,one_mul])
  exact ⟨b,(inv_eq_of_mul_eq_one_right k).symm⟩

def core : Subfield R where
  carrier := {x | ∃ a : ring F, u a.val = x}
  zero_mem' := ⟨0,map_zero _⟩
  one_mem' := ⟨1,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a,map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact inverse F u a

def reduce : ring F →+* core F u where
  toFun a := ⟨u a.val,a,rfl⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)

theorem onto : Function.Surjective (reduce F u) := by
  intro x
  obtain ⟨a,h⟩ := x.property
  exact ⟨a,Subtype.ext h⟩

variable [∀ i, IsAlgClosed (Ω i)]

theorem lift_root (p : (ring F)[X]) (hp : p.Monic) (d : 0 < p.degree) :
    ∃ x : ring F, p.eval x = 0 := by
  obtain ⟨n,hn,h⟩ := map_equal F p
  have aux (i : I) : ∃ x, (p.map (proj F i)).IsRoot x :=
    IsAlgClosed.exists_root _ (by rw [hp.degree_map]; exact d.ne')
  choose z hz using aux
  have g (i : I) : (F i ^ (n * p.natDegree.factorial)) (z i) = z i := by
    rw [pow_mul]
    exact root_period _ _ (h i) natDegree_map_le _
      ((mem_roots (hp.map (proj F i)).ne_zero).mpr (hz i))
  let w : ring F := ⟨z,n * p.natDegree.factorial,Nat.mul_pos hn (Nat.factorial_pos _),g⟩
  refine ⟨w,Subtype.ext (funext fun i => ?_)⟩
  change proj F i (p.eval w) = 0
  rw [← eval_map_apply]
  exact hz i

theorem closed : IsAlgClosed (core F u) := by
  apply IsAlgClosed.of_exists_root
  intro p hp h
  have g : p ∈ lifts (reduce F u) := (mem_lifts p).mpr
    (map_surjective (reduce F u) (onto F u) p)
  obtain ⟨q,hq,d,hm⟩ := lifts_and_degree_eq_and_monic g hp
  obtain ⟨z,hz⟩ := lift_root F q hm (by rw [d]; exact degree_pos_of_irreducible h)
  exact ⟨reduce F u z,by rw [← hq,eval_map_apply,hz,map_zero]⟩

end Holant.Oracle.Period
