import Holant.ScalarPhases

/-! Bounds for locally displayed phases are independent of the place.
Once the corrected phases are units at a given place, the individual
incidence factors can also be chosen to be units at that place. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.PhaseFlow
open Channel.Filtration.Local
open scoped Classical

def trivialPlace : Descent.Place ℂ where
  A := ⊤
  reduce := (⊤ : ValuationSubring ℂ).subtype
  vanish a ha := by
    by_contra hn
    let b : ↥(⊤ : ValuationSubring ℂ) := ⟨(a : ℂ)⁻¹,ValuationSubring.mem_top _⟩
    have he : a * b = 1 := Subtype.ext (mul_inv_cancel₀ hn)
    exact ((IsLocalRing.mem_maximalIdeal a).mp ha)
      ⟨⟨a,b,he,(mul_comm b a).trans he⟩,rfl⟩

theorem trivial_valuation {a : ℂ} (ha : a ≠ 0) : trivialPlace.A.valuation a = 1 :=
  (trivialPlace.unit_iff ⟨a,ValuationSubring.mem_top _⟩).mp ha

def circlePhase {a : ℂ} (h : star a * a = 1) : Unit trivialPlace :=
  toUnit ⟨h,trivial_valuation (right_ne_zero_of_mul (h.trans_ne one_ne_zero))⟩

@[simp] theorem circlePhase_read {a : ℂ} (h : star a * a = 1) : (circlePhase h).read = a := rfl

variable {k : Type} [Field k] (v : Descent.Place k)

theorem Unit.read_injective : Function.Injective (@Unit.read k _ v) :=
  fun _ _ h => Subtype.ext (Units.ext h)

def circleInclusion : Unit v →+ Unit trivialPlace where
  toFun x := circlePhase x.phase.1
  map_zero' := (Unit.read_injective trivialPlace) rfl
  map_add' _ _ := (Unit.read_injective trivialPlace) rfl

@[simp] theorem circleInclusion_read (x : Unit v) : (circleInclusion v x).read = x.read := rfl

theorem unit_retraction : ∃ r : Unit trivialPlace →+ Unit v,
    ∀ x, r (circleInclusion v x) = x := by
  obtain ⟨r,hr⟩ := (Module.Baer.of_divisible (Unit v)).extension_property_addMonoidHom
    (circleInclusion v) (fun _ _ h => Unit.read_injective v
      (congrArg (@Unit.read ℂ _ trivialPlace) h))
    (AddMonoidHom.id (Unit v))
  exact ⟨r,fun x => DFunLike.congr_fun hr x⟩

namespace Local

variable {E X : Type} {L : E → Type} [Fintype E]
  {a : ∀ e, X → L e} {M : Set ℂ}

theorem Listed.rephase {f : X → Unit trivialPlace} (h : Listed M a f)
    (hM : ∀ x ∈ M, x ≠ 0 → v.A.valuation x = 1)
    (g : X → Unit v) (c : Unit trivialPlace) (u : ∀ e,L e → Unit trivialPlace)
    (hg : ∀ x, circleInclusion v (g x) = c + (∑ e, u e (a e x)) + f x) :
    Listed M a g := by
  obtain ⟨r,hr⟩ := unit_retraction v
  obtain ⟨c',u',ha⟩ := h
  let θ (x : X) := c' + (∑ e, u' e (a e x)) + f x
  have hθ (x : X) : (θ x).read ∈ M := by
    simpa only [θ,Unit.read_add,Unit.read_sum] using ha x
  have hv (x : X) : UnitPhase v (θ x).read :=
    ⟨(θ x).phase.1,hM _ (hθ x) (θ x).nonzero⟩
  have ht (x : X) : (r (θ x)).read = (θ x).read := by
    have he : circleInclusion v (toUnit (hv x)) = θ x :=
      Unit.read_injective trivialPlace rfl
    rw [← he,hr]
    rfl
  refine ⟨r (c'-c),fun e j => r (u' e j-u e j),fun x => ?_⟩
  rw [← Unit.read_sum,← Unit.read_add,← Unit.read_add]
  have eq : r (c'-c) + ∑ e, r (u' e (a e x)-u e (a e x)) + g x = r (θ x) := by
    rw [← hr (g x),← map_sum,← map_add,← map_add,hg]
    apply congrArg r
    rw [Finset.sum_sub_distrib]
    unfold θ
    abel
  rw [eq,ht]
  exact hθ x

end Local
end Holant.PhaseFlow
