import Holant.SixSpan

/-! The finite diagonal test in a fixed frame. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {V W X : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {S : Set V} {T : Set W} {x : V} {y : W}

variable {I : Type} [Fintype I]

abbrev Word (I : Type) := Fin 3 → I × I

def rate (p : I → ℂ) (a : Word I) := ∏ i, p (a i).1 * star (p (a i).2)

def coefficient (u : I → V) (a : Word I) (b : Probe V) :=
  ∏ i, b.1 i (u (a i).1) * star (b.2 i (u (a i).2))

theorem expansion (u : I → V) (p : I → ℂ) :
    moment (∑ i, p i • u i) = ∑ a : Word I, rate p a • coefficient u a := by
  funext b
  let g (j : Fin 3) (a : I × I) :=
    p a.1 * star (p a.2) * (b.1 j (u a.1) * star (b.2 j (u a.2)))
  have he (j : Fin 3) :
      b.1 j (∑ i, p i • u i) * star (b.2 j (∑ i, p i • u i)) = ∑ a, g j a := by
    simp only [map_sum,map_smul,smul_eq_mul,star_sum,star_mul,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    unfold g
    ring
  simp only [moment,he,Fintype.prod_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    g,prod_mul_distrib,rate,coefficient]

omit [Fintype I] in
theorem rate_pow (p : I → ℂ) (n : ℕ) (a : Word I) :
    rate (fun i => p i ^ n) a = rate p a ^ n := by
  simp only [rate,star_pow,← mul_pow,Finset.prod_pow]

end Holant.Six
