import Holant.MachineValuation

/-!
# Discrete valuations as deformation orders
-/

set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum.OrderFunction
open WithZero

variable {A K L : Type} [CommRing A] [IsDomain A] [Field K] [Field L]

def ofValuation (ρ : A →+* K) (u : A →+* L) (hu : Function.Injective u)
    (v : Valuation L ℤᵐ⁰)
    (hv : ∀ x, v (u x) ≤ 1 ∧ (v (u x) = 1 ↔ ρ x ≠ 0)) : OrderFunction ρ := by
  classical
  have nz (x) (hx : x ≠ 0) : v (u x) ≠ 0 :=
    (Valuation.ne_zero_iff v).mpr (fun t => hx (hu (t.trans (map_zero u).symm)))
  have bound (x) (hx : x ≠ 0) : log (v (u x)) ≤ 0 := by
    apply exp_le_exp.mp
    rw [exp_log (nz _ hx),exp_zero]
    exact (hv x).1
  exact {
    val := fun x => if x = 0 then 1 else (-log (v (u x))).toNat
    cut := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      rw [ite_eq_right hx,← (hv x).2]
      constructor
      · intro t
        have h := bound x hx
        have z : log (v (u x)) = 0 := by omega
        rw [← exp_log (nz _ hx),z,exp_zero]
      · intro t
        simp [t]
    add := by
      intro x y hx hy
      rw [ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),
        map_mul,map_mul,log_mul (nz _ hx) (nz _ hy)]
      have hx' := bound x hx
      have hy' := bound y hy
      omega }

def injective (ρ : A →+* K) (h : Function.Injective ρ) : OrderFunction ρ := by
  classical
  exact {
    val := fun z => if z = 0 then 1 else 0
    cut := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      simp [hz,show ρ z ≠ 0 from fun g => hz (h (g.trans (map_zero ρ).symm))]
    add := fun _ _ hx hy => by simp [hx,hy,mul_ne_zero hx hy] }

end Holant.ClassicalSum.OrderFunction
