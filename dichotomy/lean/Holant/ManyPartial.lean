import Holant.ManySlice
import Holant.ManyBundle

/-! Partial traces compose under restriction to a list of distinct ports. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Select
open Matrix Pauli Pauli.Change Function
variable {D I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [Nonempty D] [DecidableEq D]

theorem rho_of_block {f : (I → D) → ℂ} {g : (J → D) → ℂ} (r : J ↪ I) {c : ℂ}
    (he : reduced f (block r) = c • vecMulVec g (star g)) (j : J) :
    rho f (r j) = c • rho g j := by
  let M := block (D := D) r
  let N := Change.Bundle.view (fun _ => D) (part r)ᶜ
  let e := M.split N rfl
  ext x y
  have hx (a : J → D) (z) (l : J) : e.symm (a,z) (r l) = a l :=
    congrFun (M.read_split N rfl a z).1 l
  have hy (a : J → D) (z) : update (e.symm (a,z)) (r j) y = e.symm (update a j y,z) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (funext fun l => ?_) ?_
    · change update (e.symm (a,z)) (r j) y (r l) = update a j y l
      by_cases hl : l = j
      · simp [hl]
      rw [update_of_ne (r.injective.ne hl),update_of_ne hl,hx]
    exact (show N.read (update (e.symm (a,z)) (r j) y) = N.read (e.symm (a,z)) from
      (N.eq _ _).mpr fun i hi => update_of_ne (fun h : i = r j => (Finset.mem_compl.mp hi)
        (h.symm ▸ mem_part r j)) _ _).trans (M.read_split N rfl a z).2
  rw [one_formula,← e.symm.sum_comp,Fintype.sum_prod_type,
    Matrix.smul_apply,one_formula,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [hx,hy,← Finset.ite_sum_zero]
  split
  · have h := congrArg (fun A => A a (update a j y)) he
    change reduced f M a _ = _ at h
    rw [reduced_entry f M N rfl] at h
    exact h
  rw [mul_zero]

end Holant.Many.Select
