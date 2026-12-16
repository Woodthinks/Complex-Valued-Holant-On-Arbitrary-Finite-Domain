import Holant.MachineExact
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! A common finite free order for finitely many algebraic constants.
The number-field construction is only a choice of data for the fixed
machine. It never depends on the instances supplied to that machine.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

structure Presentation (K : Type) [Field K] where
  ring : Type
  [comm : CommRing ring]
  d : ℕ
  basis : Frame d ring
  map : ring →+* K
  injective : Function.Injective map

attribute [instance] Presentation.comm

namespace Presentation
variable {K : Type} [Field K]

def generated (α : ℂ) (h : IsIntegral ℤ α) : Presentation ℂ where
  ring := Algebra.adjoin ℤ ({α} : Set ℂ)
  d := (Algebra.adjoin.powerBasis' h).dim
  basis := (Algebra.adjoin.powerBasis' h).basis
  map := (Algebra.adjoin ℤ ({α} : Set ℂ)).val.toRingHom
  injective := Subtype.val_injective

theorem represented {α : ℂ} (h : IsIntegral ℤ α) (z : ℂ)
    {a : ℤ} (ha : a ≠ 0) {m : ℕ} (v : Fin m → ℤ)
    (e : (a : ℂ)*z = ∑ j, (v j : ℂ)*α^j.val) :
    Fractional (generated α h).map z := by
  let P := generated α h
  let g : P.ring := (⟨α,Algebra.subset_adjoin (Set.mem_singleton α)⟩ :
    Algebra.adjoin ℤ ({α} : Set ℂ))
  have eg : P.map g = α := rfl
  change Fractional P.map z
  refine ⟨∑ j, (v j : P.ring) * g^j.val,(a : P.ring),?_,?_⟩
  · rw [map_intCast]
    exact Int.cast_ne_zero.mpr ha
  · simp only [map_sum,map_mul,map_intCast,map_pow,eg,e]

theorem of_algebraic {I : Type} [Fintype I] (w : I → ℂ)
    (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    ∃ P : Presentation ℂ, ∀ i, Fractional P.map (w i) := by
  let F : Alphabet Unit :=
    { count := Fintype.card I
      arity := fun _ => 0
      entry := fun j _ => w ((Fintype.equivFin I).symm j)
      algebraic := fun _ _ => hw _ }
  let index := fun i => (⟨Fintype.equivFin I i,fun _ => ()⟩ : Coordinates.Index F)
  obtain ⟨α,h,a,ha,v,hv⟩ := Coordinates.integral_model F
  refine ⟨generated α h,fun i => represented h (w i) ha (v (index i)) ?_⟩
  have e := hv (index i)
  change (a : ℂ) * w ((Fintype.equivFin I).symm (Fintype.equivFin I i)) = _ at e
  rwa [Equiv.symm_apply_apply] at e

theorem of_finite (s : Set ℂ) (hs : s.Finite) (h : ∀ z ∈ s, IsAlgebraic ℚ z) :
    ∃ P : Presentation ℂ, ∀ z ∈ s, Fractional P.map z := by
  let : Fintype s := hs.fintype
  obtain ⟨P,e⟩ := of_algebraic (fun z : s => z.val) (fun z => h z.val z.property)
  exact ⟨P,fun z hz => e ⟨z,hz⟩⟩

end Presentation
end Holant.Oracle
