import Holant.ManyNorm
import Holant.Tangent
import Mathlib.Data.Matrix.Basis

/-! The moment equations for independently changing all edge bases. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Gauge Filter Topology

variable {X : Type} [Fintype X]
theorem pair_add (A B E : M X) : pair A (B+E) = pair A B + pair A E := by
  simp only [pair_eq,mul_add,trace_add]

def stress (T N : M X) := pair T (N*T - T*N)
def variation (T N : M X) (b : Bool) (z : ℂ) (t : ℝ) :=
  T + ((t:ℂ)*z) • (N*T) + correction b z t • (T*N) +
    (((t:ℂ)*z)*correction b z t) • (N*T*N)

theorem derivative (T N : M X) (b : Bool) (z : ℂ) :
    HasDerivAt (fun t => normSq (variation T N b z t)) (2 * (z * stress T N).re) 0 := by
  simp only [normSq,stress,pair,Complex.re_sum,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  simp only [variation,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  rw [mul_comm (star _)]
  exact tangent _ _ _ _ _ _

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
def Balanced (T : Op C D) := ∀ a B, stress T (slot a B) = 0

theorem of_units {T : Op C D}
    (h : ∀ a i j, stress T (slot a (single i j (1:ℂ))) = 0) : Balanced T := by
  intro a B
  change stress T (localMap a B) = 0
  refine Matrix.induction_on' B ?_ ?_ ?_
  · simp [stress,pair]
  · intro P Q hp hq
    rw [map_add,stress,add_mul,mul_add,add_sub_add_comm,pair_add]
    unfold stress at hp hq
    rw [hp,hq,add_zero]
  · intro i j z
    have he : single i j z = z • single i j (1:ℂ) := by simp [smul_single]
    rw [he,map_smul,stress,smul_mul_assoc,mul_smul_comm,← smul_sub,pair_smul]
    exact mul_eq_zero_of_right z (h a i j)

omit [Fintype C] [DecidableEq C] in
theorem units_pair (i j : D) (x y : ℂ) (h : x + y + (if i = j then x * y else 0) = 0) :
    (1 + x • single i j (1:ℂ)) * (1 + y • single i j (1:ℂ)) = 1 := by
  have he (u v : D) (z : ℂ) :
      1 + z • single u v (1:ℂ) = Matrix.of (elementary u v z) := by
    ext a b
    simp only [Matrix.add_apply,smul_single,smul_eq_mul,mul_one,Matrix.single_apply,
      Matrix.one_apply,Matrix.of_apply,elementary]
    by_cases e : a = u <;> simp [e,Ne.symm]
  rw [he,he]
  ext a b
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,elementary_transpose i j y]
    using elementary_pair i j x y h a b

theorem nearby (T : Op C D) (a : C) (i j : D) (z : ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, variation T (slot a (single i j 1)) (decide (i = j)) z t ∈ orbit T := by
  filter_upwards [correction_law (decide (i = j)) z] with t h
  simp only [decide_eq_true_eq] at h
  have e := local_group a (units_pair _ _ _ _ h) T
  rw [slot_shift,slot_shift,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,
    add_mul,smul_mul_assoc,smul_add,smul_smul,mul_comm (correction _ _ _),← add_assoc] at e
  exact e

theorem balance {T U : Op C D} (hu : U ∈ closure (orbit T))
    (m : ∀ V ∈ closure (orbit T), normSq U ≤ normSq V) : Balanced U := by
  apply of_units
  intro a i j
  let N := slot a (single i j (1:ℂ))
  let z := star (stress U N)
  let b := decide (i=j)
  have hh : IsLocalMin (fun t => normSq (variation U N b z t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), normSq (variation U N b z 0) ≤ normSq (variation U N b z t)
    have he : variation U N b z 0 = U := by simp [variation]
    rw [he]
    filter_upwards [nearby U a i j z] with t ht
    obtain ⟨g,hg⟩ := ht
    apply m
    exact hg ▸ translate hu g
  have r := hh.hasDerivAt_eq_zero (derivative U N b z)
  rw [show z = star (stress U N) from rfl,mul_comm (star _),Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re] at r
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp r).resolve_left two_ne_zero)

theorem balanced_exists (T : Op C D) : ∃ U ∈ closure (orbit T), Balanced U := by
  obtain ⟨U,h,m⟩ := minimum T
  exact ⟨U,h,balance h m⟩

end Holant.Many
