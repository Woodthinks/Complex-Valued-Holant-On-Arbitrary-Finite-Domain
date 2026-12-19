import Holant.ClassicalRoutePhaseAction

/-! On a loop with fixed weight spaces the transported phases commute.
The phases contributing to that loop supply one inverse reference
power per marked visit, while all other phases contribute scalars. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem phased_product (L : List (Op X × Bool)) (B : (Op X)ˣ) (m : ℕ)
    (h : L.Pairwise (fun a b => Commute a.1 b.1))
    (hp : ∀ a ∈ L, ∃ c : ℂ,c ≠ 0 ∧
      a.1 ^ m = c • (if a.2 then ↑B⁻¹ else 1)) :
    ∃ c : ℂ,c ≠ 0 ∧ ((L.map Prod.fst).prod)^m =
      c • ((↑(B⁻¹) : Op X) ^ L.countP Prod.snd) := by
  induction L with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons a L ih =>
    have hc := List.pairwise_cons.mp h
    obtain ⟨d,hd,he⟩ := ih hc.2 (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    obtain ⟨c,hc',ha⟩ := hp a List.mem_cons_self
    have ht : Commute a.1 (L.map Prod.fst).prod :=
      Commute.list_prod_right _ _ (fun r hr => by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
        exact hc.1 y hy)
    refine ⟨c*d,mul_ne_zero hc' hd,?_⟩
    simp only [List.map_cons,List.prod_cons,List.countP_cons]
    rw [ht.mul_pow,ha,he,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    cases a.2
    · simp
    · simp [pow_succ']

theorem phase_cancellation (L : List (Op X × Bool)) (M : Op X) (B : (Op X)ˣ)
    (m : ℕ) (h : L.Pairwise (fun a b => Commute a.1 b.1))
    (hc : ∀ a ∈ L, Commute M a.1)
    (hp : ∀ a ∈ L, ∃ c : ℂ,c ≠ 0 ∧
      a.1 ^ m = c • (if a.2 then ↑B⁻¹ else 1))
    {d : ℂ} (hd : d ≠ 0) (hM : M ^ m = d • ((B : Op X) ^ L.countP Prod.snd)) :
    ∃ c : ℂ,c ≠ 0 ∧ (M * (L.map Prod.fst).prod)^m = c • (1 : Op X) := by
  obtain ⟨b,hb,hB⟩ := phased_product L B m h hp
  have comm : Commute M (L.map Prod.fst).prod :=
    Commute.list_prod_right _ _ (fun r hr => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      exact hc y hy)
  refine ⟨d*b,mul_ne_zero hd hb,?_⟩
  rw [comm.mul_pow,hM,hB,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  let n := L.countP Prod.snd
  have eq : (B : Op X)^n * (↑(B⁻¹) : Op X)^n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel]
    rfl
  rw [eq]

end Holant.Pauli.Route
