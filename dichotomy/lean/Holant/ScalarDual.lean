import Holant.ScalarNetwork

/-! The transpose of the two incidence maps, with arbitrary coefficient
group. In particular products of phases use the same calculation as
sums of real valuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {V E : Type} {L : E → Type} {A : V → Type}
    [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]
variable {R : Type} [AddCommGroup R]
namespace Network
variable (P : Network L A)

def pull (b : Bool) (w : ∀ e, L e → R) (x : Cell A) : R :=
  ∑ e, ∑ a, letter x ⟨P.site e b,a⟩ • w e (P.label e b a)

omit [∀ e,Fintype (L e)] in
theorem pull_pair (b : Bool) (w : ∀ e, L e → R) (n : Cell A → ℤ) :
    pairing (P.pull b w) n = ∑ e, ∑ a, n ⟨P.site e b,a⟩ • w e (P.label e b a) := by
  let F : (Cell A → ℤ) →+ R := {
    toFun t := ∑ e, ∑ a, t ⟨P.site e b,a⟩ • w e (P.label e b a)
    map_zero' := by simp
    map_add' x y := by simp [add_smul,sum_add_distrib] }
  exact (pairing_hom F n).symm

omit [Fintype V] [Fintype E] in
theorem mass_pair (b : Bool) (w : ∀ e, L e → R) (n : Cell A → ℤ) (e : E) :
    (∑ j, P.mass n e b j • w e j) =
    ∑ a, n ⟨P.site e b,a⟩ • w e (P.label e b a) := by
  simp only [mass,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (P.label e b a) (mem_univ _)]
  · simp
  intro j _ hne
  simp [Ne.symm hne]

omit [Fintype E] [∀ e,Fintype (L e)] in
theorem vertex (c : V → R) (x : Cell A) :
    ∑ v, volume (letter x) v • c v = c x.1 := by
  have e := pairing_letter (fun y : Cell A => c y.1) x
  simpa only [pairing,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fintype.sum_sigma,
    volume,sum_smul] using e

theorem transpose (w : Row V L → R) (x : Cell A) :
    pairing w (P.matrix (letter x)) =
      w (.inl x.1) + (P.pull false (fun e j => w (.inr ⟨e,j⟩)) x -
        P.pull true (fun e j => w (.inr ⟨e,j⟩)) x) := by
  change ∑ y, P.matrix (letter x) y • w y = _
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  let u := fun e j => w (.inr ⟨e,j⟩)
  change (∑ v, volume (letter x) v • w (.inl v)) + (∑ e, ∑ j,
    (P.mass (letter x) e false j - P.mass (letter x) e true j) • u e j) = _
  simp only [vertex (fun v => w (.inl v)),sub_smul,sum_sub_distrib,P.mass_pair _ u]
  rfl

theorem residual [DivisibleBy R ℤ] (f : Cell A → R) :
    ∃ (c : V → R) (u : ∀ e,L e → R), ∀ x, f x =
      pairing f (P.matrix.relation x) +
        (c x.1 + (P.pull false u x - P.pull true u x)) := by
  obtain ⟨w,hw⟩ := Incidence.decompose P.matrix f
  exact ⟨fun v => w (.inl v),fun e j => w (.inr ⟨e,j⟩),fun x =>
    (hw x).trans (congrArg (_ + ·) (P.transpose w x))⟩

end Network
end Holant.PhaseFlow
