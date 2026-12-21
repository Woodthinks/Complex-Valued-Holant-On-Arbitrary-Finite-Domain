import Holant.Words
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Simultaneous interpolation on marks and exact symmetric-power
bounds on the number and length of ordinary words. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Interpolate
open Module Holant.Interpolation
variable {X J : Type}

/-- Evaluation on any space of tests, with no premise of independence
of the chosen sample points. -/
theorem fixed [Fintype J] (H : Submodule ℂ (X → ℂ)) (g : X) (u : J → X) :
    (∃ c : J → ℂ, ∀ P ∈ H, P g = ∑ j, c j * P (u j)) ↔
    (∀ P ∈ H, (∀ j, P (u j) = 0) → P g = 0) := by
  constructor
  · rintro ⟨c,h⟩ P hp k
    rw [h P hp]
    simp [k]
  · intro h
    let T : H →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j =>
      (LinearMap.proj (u j)).comp H.subtype
    let t : Dual ℂ H := (LinearMap.proj g).comp H.subtype
    have ht : t ∈ T.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
      intro P hp
      exact h P P.property (fun i => congrFun (LinearMap.mem_ker.mp hp) i)
    obtain ⟨φ,e⟩ := ht
    refine ⟨fun j => φ (Pi.basisFun ℂ J j),?_⟩
    intro P hp
    let p : H := ⟨P,hp⟩
    change t p = _
    rw [← e]
    change φ (T p) = _
    have z := congrArg φ ((Pi.basisFun ℂ J).sum_repr (T p))
    rw [← z,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm]
    rfl

variable {I A : Type}

def pattern (n : ℕ) (w : Fin n → I) : Sym I n :=
  Sym.mk ((Finset.univ : Finset (Fin n)).val.map w) (by simp)

def unsym (I : Type) (n : ℕ) :
    (Sym I n → ℂ) →ₗ[ℂ] ((Fin n → I) → ℂ) :=
  LinearMap.pi fun w => LinearMap.proj (pattern n w)

theorem symmetric_power (n : ℕ) (x : I → ℂ) :
    power n x ∈ LinearMap.range (unsym I n) := by
  refine ⟨fun m => ((m : Multiset I).map x).prod, ?_⟩
  funext w
  change ((((Finset.univ : Finset (Fin n)).val.map w).map x).prod) = _
  rw [Multiset.map_map]
  rfl

theorem dimension [Fintype I] (S : Set (I → ℂ)) (n : ℕ) :
    finrank ℂ (layer S n) ≤ (Fintype.card I + n - 1).choose n := by
  classical
  have h : layer S n ≤ LinearMap.range (unsym I n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact symmetric_power n x
  refine (Submodule.finrank_mono h).trans ((unsym I n).finrank_range_le.trans ?_)
  simp [Sym.card_sym_eq_choose]

/-- All contexts of degree n use the same coefficients. Word lengths and
sample sizes are bounded by the number of symmetric monomials. -/
theorem short_sample [Fintype I] (B : A → I → I → ℂ) (u : I → ℂ) (n : ℕ) :
    ∃ s : Finset (List A), s.card ≤ (Fintype.card I + n - 1).choose n ∧
      (∀ y ∈ s, y.length ≤ (Fintype.card I + n - 1).choose n) ∧
      ∀ v ∈ cone (Set.range (run B u)), ∃ c : s → ℂ,
        ∀ L : Dual ℂ ((Fin n → I) → ℂ),
          L (power n v) = ∑ i : s, c i * L (power n (run B u i)) := by
  let w := power n ∘ run B u
  have step (a : A) : ∃ L : Module.End ℂ ((Fin n → I) → ℂ), ∀ y, L (w y) = w (a::y) :=
    ⟨liftPower n (B a),fun y => liftPower_power _ _ _⟩
  have bd : finrank ℂ (Submodule.span ℂ (Set.range w)) ≤
      (Fintype.card I + n - 1).choose n := by
    dsimp only [w]
    rw [Set.range_comp]
    exact dimension _ _
  obtain ⟨s,hs,hl,eq⟩ := short_words w step bd
  refine ⟨s,hs,hl,fun v hv => ?_⟩
  have he : power n v ∈ Submodule.span ℂ (Set.range w) := by
    dsimp only [w]
    rw [Set.range_comp]
    exact power_mem_layer hv n
  rw [← eq,reached] at he
  have ee : w '' (s : Set (List A)) = Set.range (fun i : s => w i) := by ext; simp
  rw [ee] at he
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp he
  refine ⟨c,fun L => ?_⟩
  rw [← h,map_sum]
  simp only [map_smul,smul_eq_mul,w,Function.comp_apply]

end Holant.Framework.Interpolate
