import Holant.ScalarCover

/-! Summing over the starting sheets accounts for every multiplicity
on each local table and on each positive end. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {V E : Type} {L : E → Type} {A : V → Type}
    [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]
variable {B Ω Ω' T : Type} [Fintype B]
namespace Network
variable {P : Network L A} {n : T → Cell A → ℕ}
variable {R : Type} [AddCommGroup R] [Fintype Ω]
namespace Cover
variable (F : P.Cover n B Ω)

def cost (f : Cell A → R) (t : T) (b : B) :=
  ∑ q, ∑ v, f ⟨v,F.word t b q v⟩

def charge (u : ∀ e : Ω × E, L e.2 → R) (t : T) (b : B) :=
  ∑ e, u e (F.labels t b e)

omit [Fintype E] [∀ e,Fintype (L e)] in
theorem sum_cost (f : Cell A → R) (t : T) :
    ∑ b, F.cost f t b = Fintype.card Ω • pairing f (Incidence.integral (n t)) := by
  unfold cost
  rw [sum_comm,← card_univ,← sum_const]
  refine sum_congr rfl fun q _ => ?_
  change _ = ∑ x : Cell A, (n t x : ℤ) • f x
  rw [sum_comm,Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  simpa only [natCast_zsmul] using (F.counts t q v).sum (fun a => f ⟨v,a⟩)

omit [Fintype V] [∀ e,Fintype (L e)] in
theorem sum_charge (u : ∀ e : Ω × E, L e.2 → R) (t : T) :
    ∑ b, F.charge u t b = ∑ e, ∑ a, n t ⟨P.site e false,a⟩ •
      ∑ q, u (q,e) (P.label e false a) := by
  unfold charge
  rw [sum_comm,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [smul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun a q =>
    n t ⟨P.site e false,a⟩ • u (q,e) (P.label e false a))]
  refine sum_congr rfl fun q _ => ?_
  exact (F.counts t q (P.site e false)).sum (fun a => u (q,e) (P.label e false a))

end Cover
end Network
end Holant.PhaseFlow
