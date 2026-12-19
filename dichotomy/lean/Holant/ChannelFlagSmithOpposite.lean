import Holant.ChannelFlagSmithWeight
import Holant.ChannelFlagSmithExtension

/-!
# Two opposite limits over an arbitrary valuation ring

Integral changes reduce to ordinary group elements. A diagonal
character determines which of the two coefficients must vanish.
At weight zero the two coefficients agree after applying one
diagonal change over the residue overfield.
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


variable {k : Type} [Field k] {A : ValuationSubring K}
    (φ : A →+* k) (hv : ∀ a ∈ IsLocalRing.maximalIdeal A, φ a = 0)

include hv in
theorem value_one {a : A} (h : φ a ≠ 0) : A.valuation (A.subtype a) = 1 :=
  (A.valuation_lt_one_or_eq_one a).resolve_left fun hl =>
    h (hv a ((A.valuation_lt_one_iff a).mpr hl))

theorem value_unit {χ : Kˣ →* kˣ}
    (he : ∀ u : Aˣ, χ (Units.map A.subtype.toMonoidHom u) = Units.map φ.toMonoidHom u)
    {a b : A} {m : Kˣ} (e : (b : K) = (m : K) * (a : K)) (h : A.valuation m = 1) :
    φ b = (χ m : k) * φ a := by
  obtain ⟨v,hv⟩ := (A.valuation_eq_iff _ _).mp (h.trans A.valuation.map_one.symm)
  rw [mul_one] at hv
  have hm : m = Units.map A.subtype.toMonoidHom v := Units.ext hv.symm
  have hb : b = (v : A) * a := Subtype.ext (e.trans (congrArg (· * (a : K)) hv.symm))
  rw [hm,he,hb,map_mul]
  rfl

variable [IsAlgClosed k]

include hv in
theorem opposite {f h : Tensor A C D}
    (e : Orbit (A.subtype ∘ f) (A.subtype ∘ h)) :
    ∃ t, Step (φ ∘ f) t ∧ Step (φ ∘ h) t := by
  obtain ⟨U,V,u,hu⟩ := smith_tensor A e
  obtain ⟨w,hw⟩ := realize_signs A u
  obtain ⟨χ,he⟩ := lift_units A φ
  let d := fun c i => χ (u c i)
  let q := diag d * change φ V
  let g := change φ U
  have hq (x : Word C D) :
      act q (φ ∘ f) x = (χ (monomial u x) : k) * φ (integralAct V f x) := by
    unfold q d
    rw [act_mul,diag_act,← integral_map,monomial_map]
    rfl
  have hg (x : Word C D) : act g (φ ∘ h) x = φ (integralAct U h x) :=
    congrFun (integral_map φ U h).symm x
  have val (x : Word C D) : A.valuation (A.subtype (integralAct U h x)) =
      A.valuation ((monomial u x : Kˣ) : K) * A.valuation (A.subtype (integralAct V f x)) := by
    rw [hu,map_mul]
  refine ⟨grade (act q (φ ∘ f)) w,⟨q,w,?_,rfl⟩,g,-w,?_,?_⟩
  · intro x hx
    rw [hq] at hx
    have e := val x
    rw [value_one φ hv (right_ne_zero_of_mul hx),mul_one] at e
    rcases (e.symm.trans_le (A.valuation_le_one _)).lt_or_eq with h|h
    · exact ((hw x).2.1 h).le
    exact ((hw x).2.2 h).le
  · intro x hx
    rw [hg] at hx
    rw [neg_weight,neg_nonpos]
    have e := val x
    rw [value_one φ hv hx] at e
    have hl : 1 ≤ A.valuation ((monomial u x : Kˣ) : K) := by
      apply e.trans_le
      simpa only [mul_one] using!
        mul_le_mul_of_nonneg_left (A.valuation_le_one (integralAct V f x))
          (show 0 ≤ A.valuation ((monomial u x : Kˣ) : K) from zero_le)
    rcases hl.lt_or_eq with h|h
    · exact ((hw x).1 h).le
    exact ((hw x).2.2 h.symm).symm.le
  · funext x
    simp only [grade,neg_weight,neg_eq_zero,hg,hq]
    split
    · rename_i h
      apply value_unit φ he (hu x)
      exact le_antisymm (not_lt.mp (fun e => h.not_gt ((hw x).1 e)))
        (not_lt.mp (fun e => h.not_lt ((hw x).2.1 e)))
    · rfl


end Smith

end Holant.Channel.Filtration