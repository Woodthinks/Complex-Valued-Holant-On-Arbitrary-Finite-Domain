import Framework.Symmetric

/-! A polynomial square root modulo a list of nonzero linear factors. One scalar correction lifts the root at each step, even for repeated factors. -/
set_option autoImplicit false
set_option maxHeartbeats 925000
noncomputable section
namespace Holant.Framework.Roots
open Polynomial

theorem scalar {a t q b : ℂ} (p : a≠0) (h : t^2-a=q*b) :
    ∃ c : ℂ, b+2*c*t+c^2*q=0 := by
  by_cases z : q=0
  · have m : t≠0 := by
      intro e
      simp [z,e,p] at h
    refine ⟨-b/(2*t),?_⟩
    rw [z]
    field_simp
    ring
  obtain ⟨y,s⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
  refine ⟨(y-t)/q,?_⟩
  field_simp
  linear_combination s - h

theorem extend {a : ℂ} (p : a≠0) {q t : ℂ[X]} (d : q ∣ t^2-X) :
    ∃ u : ℂ[X], (X-C a)*q ∣ u^2-X := by
  obtain ⟨b,h⟩ := d
  have w := congrArg (eval a) h
  rw [eval_sub,eval_pow,eval_X,eval_mul] at w
  obtain ⟨c,e⟩ := scalar p w
  let l := b+2*C c*t+C c^2*q
  have r : X-C a ∣ l := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simpa [l] using e
  refine ⟨t+C c*q,?_⟩
  have eq : (t+C c*q)^2-X=l*q := by
    unfold l
    linear_combination h
  rw [eq]
  exact mul_dvd_mul_right r q

theorem monic (u : Multiset ℂ) (k : ∀ x ∈ u, x≠0) :
    ∃ t : ℂ[X], (u.map fun x => X-C x).prod ∣ t^2-X := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨t,a⟩ := ih (fun y m => k y (Multiset.mem_cons_of_mem m))
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact extend (k _ (Multiset.mem_cons_self ..)) a

end Holant.Framework.Roots
