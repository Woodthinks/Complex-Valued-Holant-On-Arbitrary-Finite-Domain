import Holant.DescentGauge

/-! Local initial forms of a packed integral tensor. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]
open Channel.Filtration Physical Weight
variable {C W D : Type} {I A : W → Type}

variable (v : Place k) (pin : (Σ u, I u) ≃ C × Bool)
    (ℓ : C → D → D) (P : Pattern C D I A)

def bundle [Fintype W] (g : Input v.A D I) : Packed.Tensor v.A C D :=
  fun j => ∏ u, g u (layout pin D j u)

def complexify (g : Input v.A D I) : Input ℂ D I := fun u r => (g u r : ℂ)

def reduce (g : Input v.A D I) : Input k D I := fun u r => v.reduce (g u r)

variable {v} (g : Input v.A D I)

theorem bundle_special [Fintype W] :
    v.reduce ∘ bundle v pin g = pack pin (reduce v g) := by
  funext x
  simp only [bundle,pack,Function.comp_apply,map_prod,reduce]

theorem bundle_generic [Fintype W] :
    v.A.subtype ∘ bundle v pin g = pack pin (complexify v g) := by
  funext x
  rw [Function.comp_apply,bundle,map_prod]
  rfl

/-- The unit factors have already been absorbed into the integral array.
Every remaining supported tuple has a nonzero residue component. -/
structure Model (v : Place k) (p : ℕ) (P : Pattern C D I A) (ℓ : C → D → D)
    (s : (Σ u,A u) → ℚ) (f : Input ℂ D I) (g : Input v.A D I) : Prop where
  active : ∀ u t, Supported P.pin ℓ (reduce v g) u t ↔ ∃ x, P.tuple u x = t
  form : ∀ u r, (g u r = 0 ∧ f u r = 0) ∨ ∃ x, kind P.pin ℓ u r = P.tuple u x ∧
    f u r = power p (s ⟨u,x⟩) * (g u r : ℂ)

variable {P ℓ} [Fintype W] [Fintype C] [Fintype D] [∀ u, Fintype (I u)]
    [∀ u, Fintype (A u)] {L : C → Submodule ℚ (D → ℚ)} {s : (Σ u,A u) → ℚ}
    (H : P.Selection L s)

def keep (u : W) (t : I u → D) : Prop :=
  ∀ i, P.survives H.m (P.pin ⟨u,i⟩).1 (t i)

def face (ℓ : C → D → D) (H : P.Selection L s) (g : Input v.A D I) : Input v.A D I :=
  fun u r => if keep H u (kind P.pin ℓ u r) then g u r else 0

variable {g} {p : ℕ} {f : Input ℂ D I} (h : Model v p P ℓ s f g)
include h
omit [Fintype C] [Fintype D]

theorem Model.support (u : W) (t : I u → D) :
    Supported P.pin ℓ (reduce v (face ℓ H g)) u t ↔
    (∃ x, P.tuple u x = t) ∧ keep H u t := by
  rw [← h.active]
  constructor
  · rintro ⟨r,hr,rfl⟩
    by_cases e : keep H u (kind P.pin ℓ u r)
    · exact ⟨⟨r,by simpa only [reduce,face,ite_eq_left e] using hr,rfl⟩,e⟩
    simp [reduce,face,e] at hr
  rintro ⟨⟨r,hr,rfl⟩,e⟩
  exact ⟨r,by simpa only [reduce,face,ite_eq_left e] using hr,rfl⟩

theorem Model.subordinate (u : W) (r : I u → D)
    (hr : reduce v (face ℓ H g) u r ≠ 0) : f u r ≠ 0 := by
  have hg : g u r ≠ 0 := fun e => hr (by simp [reduce,face,e])
  obtain ⟨x,_,hx⟩ := (h.form u r).resolve_left fun e => hg e.1
  rw [hx]
  exact mul_ne_zero (power_ne _ _) fun e => hg (Subtype.ext e)

omit h in
theorem no_cut (all : ∀ u t, keep H u (P.tuple u t)) (x : Σ u,A u) : 0 < H.m x :=
  (H.edgewise x.1 x.2).mpr (all _ _)

end Holant.Descent
