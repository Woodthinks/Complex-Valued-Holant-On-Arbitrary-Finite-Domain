import Holant.ScalarLocal
import Holant.ScalarAverage

/-! The right side of the powered unary factorization has the same
product for every test. The left side detects exactly one prescribed
integer relation of the phase on the local support. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Local
open Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    (a : ∀ e, X → L e)

variable {B Ω : Type} [Fintype B] [Fintype Ω] {d : ℕ} {n : Option X → X → ℕ}
    {a : ∀ e,X → L e} (F : (double a).Cover (together n) B Ω)

omit [∀ e,Fintype (L e)] [Fintype Ω] in
theorem matching (h : Samples a d n) (t : Option X) (z : Ω × E) :
    ∃ σ : Equiv.Perm B, ∀ b, F.labels none (σ b) z = F.labels t b z := by
  obtain ⟨q,e⟩ := z
  apply match_sheets (fun b => F.labels t b (q,e)) (fun b => F.labels none b (q,e))
  intro j
  have eq (u : Option X) :
      Fintype.card {b // F.labels u b (q,e) = j} =
        (double a).mass (together n u) e true j := by
    rw [← (h.schedule u).2.2]
    exact (F.counts u q false).count (a e) j
  rw [eq,eq]
  rfl

omit [∀ e,Fintype (L e)] in
theorem same (h : Samples a d n) (t : Option X) (u : ∀ z : Ω × E, L z.2 → ℂ) :
    (∏ b, ∏ z, u z (F.labels t b z)) = ∏ b, ∏ z, u z (F.labels none b z) := by
  rw [prod_comm,prod_comm (s := (univ : Finset B)) (t := (univ : Finset (Ω × E)))]
  refine prod_congr rfl fun z _ => ?_
  obtain ⟨σ,hσ⟩ := matching F h t z
  rw [← Equiv.prod_comp σ (fun b => u z (F.labels none b z))]
  exact prod_congr rfl fun b _ => congrArg (u z) (hσ b).symm

variable {R : Type} [AddCommGroup R]

def signed (f : X → R) (x : Cell (fun _ : Bool => X)) :=
  if x.1 then -f x.2 else f x.2

theorem difference (f : X → R) (n : Option X → X → ℕ) (t : Option X) :
    pairing (signed f) (Incidence.integral (together n t)) =
      pairing f (Incidence.integral (n t) - Incidence.integral (n none)) := by
  rw [map_sub]
  simp only [pairing,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fintype.sum_sigma,Fintype.sum_bool,
    signed,together,Incidence.integral,ite_true,Bool.false_eq_true,ite_false,
    smul_neg,sum_neg_distrib]
  abel

omit [Fintype E] [∀ e,Fintype (L e)] in
theorem sample_cost (f : X → R) (t : Option X) :
    ∑ b, F.cost (signed f) t b = Fintype.card Ω •
      pairing f (Incidence.integral (n t) - Incidence.integral (n none)) := by
  rw [F.sum_cost,difference]

end Holant.PhaseFlow.Local
