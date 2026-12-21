import Framework.Recurrence
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Actual matrix orbits as finite sums of generalized exponential sequences.
The index of the zero root only affects the starting point. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.Difference
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (T : End ℂ V)

def orbit (b : ℕ) (L : Dual ℂ V) : V →ₗ[ℂ] (ℕ → ℂ) :=
  LinearMap.pi fun n => L.comp (T^(n+b))

theorem intertwines (b : ℕ) (L : Dual ℂ V) (u : ℂ) (x : V) (k : ℕ) :
    (step u ^ k) (orbit T b L x) = orbit T b L (((T-u • 1)^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' (T-u • 1),End.mul_apply,End.mul_apply,ih]
    funext i
    rw [step_apply]
    simp only [orbit,LinearMap.pi_apply,LinearMap.comp_apply,Nat.succ_add,pow_succ,
      End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul]

variable [FiniteDimensional ℂ V]

def modes : Finset ℂ := (T.finite_hasEigenvalue.subset
  (show {a | T.HasEigenvalue a ∧ a ≠ 0} ⊆ {a | T.HasEigenvalue a} from fun _ h => h.1)).toFinset

theorem mem_modes {u : ℂ} : u ∈ modes T ↔ T.HasEigenvalue u ∧ u ≠ 0 :=
  Set.Finite.mem_toFinset _

/-- A bound on the largest Jordan block at the nonzero roots. -/
def Blocks (k : ℕ) : Prop :=
  ∀ u ∈ modes T, ∀ x ∈ T.maxGenEigenspace u, ((T-u • 1)^k) x = 0

theorem full_bound (u : ℂ) (x : V) (hx : x ∈ T.maxGenEigenspace u) :
    ((T-u • 1)^finrank ℂ V) x = 0 := by
  rwa [End.maxGenEigenspace_eq_genEigenspace_finrank,End.genEigenspace_nat,
    LinearMap.mem_ker] at hx

theorem blocks_exist : Blocks T (finrank ℂ V) := fun u _ x => full_bound T u x

theorem expansion {b a : ℕ} (zero : ∀ x ∈ T.maxGenEigenspace 0, (T^b) x = 0)
    (blocks : Blocks T a) (L : Dual ℂ V) (x : V) :
    ∃ f : modes T → ℕ → ℂ, orbit T b L x = ∑ j, f j ∧
      ∀ j, (step j.val ^ a) (f j) = 0 := by
  classical
  have hx : x ∈ ⨆ μ, T.maxGenEigenspace μ := by
    rw [End.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun y => ∃ f : modes T → ℕ → ℂ,
    orbit T b L y = ∑ j, f j ∧ ∀ j, (step j.val ^ a) (f j) = 0) hx ?_ ?_ ?_
  · intro u x hx
    by_cases ex : u ∈ modes T
    · let i : modes T := ⟨u,ex⟩
      refine ⟨fun j => if j=i then orbit T b L x else 0,by simp,fun j => ?_⟩
      by_cases h : j=i
      · subst j
        simp only [↓reduceIte,intertwines]
        rw [blocks u ex x hx,map_zero]
      · simp [h]
    · refine ⟨0,?_,by simp⟩
      simp only [Pi.zero_apply,Finset.sum_const_zero]
      by_cases hu : u = 0
      · subst u
        funext n
        change L ((T^(n+b)) x) = 0
        rw [pow_add,End.mul_apply,zero x hx,map_zero,map_zero]
      · have e : T.maxGenEigenspace u = ⊥ := by
          rw [End.maxGenEigenspace_eq_genEigenspace_finrank]
          by_contra hn
          exact ex ((mem_modes T).mpr
            ⟨End.hasEigenvalue_of_hasGenEigenvalue (End.hasGenEigenvalue_iff.mpr hn),hu⟩)
        rw [e,Submodule.mem_bot] at hx
        rw [hx,map_zero]
  · exact ⟨0,by simp,by simp⟩
  · intro x y ih jh
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := jh
    exact ⟨fun j => f j + g j,by rw [map_add,hf,hg,Finset.sum_add_distrib],
      fun j => by rw [map_add,ef,eg,add_zero]⟩

end Holant.Framework.Difference
