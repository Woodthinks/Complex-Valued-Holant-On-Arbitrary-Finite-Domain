import Holant.ChannelFlagSmithUnits
import Holant.ChannelFlagExtension

/-!
# Valuation-ring frames on a packed tensor

The same integral frame acts in the fraction field and the residue
field. A diagonal change acts by a multiplicative character, with
inverse factors in the dual slots.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset Matrix
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [CommRing R]

open Packed
open Physical (Group)

variable {C : Type} [Fintype C] [DecidableEq C]


abbrev Frames (R C D : Type) [CommRing R] [Fintype D] [DecidableEq D] :=
  C → (Matrix D D R)ˣ

def change (φ : R →+* K) (g : Frames R C D) : Group K C D := fun c => transport φ (g c)

def entries (g : Frames R C D) (x y : Word C D) : R :=
  ∏ i : C × Bool, if i.2 then (g i.1).inv (y i) (x i) else (g i.1).val (x i) (y i)

def integralAct (g : Frames R C D) (f : Tensor R C D) (x : Word C D) :=
  ∑ y, entries g x y * f y

omit [DecidableEq C] in
theorem entries_map (φ : R →+* K) (g : Frames R C D) (x y : Word C D) :
    φ (entries g x y) = kernel (change φ g) x y := by
  rw [entries,map_prod]
  refine prod_congr rfl fun i _ => ?_
  cases i.2 <;> simp only [Bool.false_eq_true,↓reduceIte,Fiber.entry] <;> rfl

theorem integral_map (φ : R →+* K) (g : Frames R C D) (f : Tensor R C D) :
    φ ∘ integralAct g f = act (change φ g) (φ ∘ f) := by
  funext x
  simp only [Function.comp_apply,integralAct,map_sum,map_mul,entries_map,act]

def monomial {G : Type} [CommGroup G] (u : C → D → G) (x : Word C D) :=
  ∏ i : C × Bool, if i.2 then (u i.1 (x i))⁻¹ else u i.1 (x i)

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem monomial_map {G H : Type} [CommGroup G] [CommGroup H]
    (χ : G →* H) (u : C → D → G) (x : Word C D) :
    monomial (fun c j => χ (u c j)) x = χ (monomial u x) := by
  simp [monomial,map_prod,apply_ite χ]

def diag (u : C → D → Kˣ) : Group K C D := fun c => diagUnit (u c)

omit [DecidableEq C] in
theorem diag_kernel (u : C → D → Kˣ) (x : Word C D) :
    kernel (diag u) x x = (monomial u x : Kˣ).val := by
  rw [kernel,monomial]
  change _ = (Units.coeHom K) _
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  cases h : i.2 <;> simp [Fiber.entry,diag,diagUnit]

theorem diag_act (u : C → D → Kˣ) (f : Tensor K C D) (x : Word C D) :
    act (diag u) f x = (monomial u x : Kˣ).val * f x := by
  rw [act,sum_eq_single_of_mem x (mem_univ _)]
  · rw [diag_kernel]
  intro y _ hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  apply mul_eq_zero_of_left
  exact prod_eq_zero (mem_univ i) (by simp [Fiber.entry,diag,diagUnit,hi,hi.symm])

omit [Fintype C] [DecidableEq C] in
theorem simultaneous (A : ValuationSubring K) (g : Group K C D) :
    ∃ (U V : Frames A C D) (u : C → D → Kˣ),
      change A.subtype U * g = diag u * change A.subtype V := by
  choose U V u h using fun c => smith A (g c)
  exact ⟨U,V,u,funext h⟩

theorem smith_tensor (A : ValuationSubring K) {f h : Tensor A C D}
    (e : Orbit (A.subtype ∘ f) (A.subtype ∘ h)) :
    ∃ (U V : Frames A C D) (u : C → D → Kˣ), ∀ x,
      A.subtype (integralAct U h x) = (monomial u x : Kˣ).val * A.subtype (integralAct V f x) := by
  obtain ⟨g,hg⟩ := e
  obtain ⟨U,V,u,he⟩ := simultaneous A g
  refine ⟨U,V,u,fun x => ?_⟩
  have ht := congrArg (fun z => act z (A.subtype ∘ f)) he
  simp only [act_mul,hg,← integral_map] at ht
  exact (congrFun ht x).trans (diag_act _ _ _)


end Smith

end Holant.Channel.Filtration