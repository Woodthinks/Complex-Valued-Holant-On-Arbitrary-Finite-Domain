import Holant.ScalarDual
import Holant.ScalarCover
import Holant.ScalarUnits

/-! Local phase detection. The second copy is an adjoint with fixed
multiplicities. Every test varies the first copy alone, keeping all
label counts fixed, including its total even for a nullary vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Local
open Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    (a : ∀ e, X → L e)

def incidence : Incidence X (Option (Σ e, L e)) where
  toFun n := fun o => Option.elim o (∑ x, n x)
    (fun z => ∑ x, if a z.1 x = z.2 then n x else 0)
  map_add' x y := by
    funext o
    rcases o with _ | ⟨e,j⟩ <;>
      simp only [Option.elim_none,Option.elim_some,Pi.add_apply,ite_add_zero,sum_add_distrib]
  map_smul' r n := by
    funext o
    rcases o with _ | ⟨e,j⟩ <;> simp [mul_sum,mul_ite]

def double : Network L (fun _ : Bool => X) where
  site _ b := b
  label e _ := a e

def together (n : Option X → X → ℕ) (t : Option X) : Cell (fun _ : Bool => X) → ℕ :=
  fun y => if y.1 then n none y.2 else n t y.2

theorem transpose {R : Type} [AddCommGroup R] (w : Option (Σ e,L e) → R) (x : X) :
    pairing w (incidence a (letter x)) =
      w none + ∑ e, w (some ⟨e,a e x⟩) := by
  change (∑ y,incidence a (letter x) y • w y) = _
  rw [Fintype.sum_option,Fintype.sum_sigma]
  have h (e : E) (j : L e) : incidence a (letter x) (some ⟨e,j⟩) =
      if a e x = j then 1 else 0 := by
    change (∑ y, if a e y = j then letter x y else 0) = _
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp [letter]
    intro i _ hi
    simp [letter,hi]
  have h0 : incidence a (letter x) none = 1 := by
    change ∑ y, letter x y = 1
    simp [letter,Pi.single_apply]
  simp only [h0,h,ite_smul,zero_smul,one_smul]
  simp

structure Samples (d : ℕ) (n : Option X → X → ℕ) : Prop where
  pos : 0 < d
  schedule : ∀ t,(double a).Schedule d (together n t)
  resolve : ∀ (R : Type) [AddCommGroup R] [DivisibleBy R ℤ] (f : X → R),
    ∃ (c : R) (u : ∀ e,L e → R), ∀ x,
      f x = pairing f (Incidence.integral (n (some x)) - Incidence.integral (n none)) +
        (c + ∑ e, u e (a e x))

theorem samples [Nonempty X] : ∃ d n, Samples a d n := by
  obtain ⟨n,c,hc,hn,hi,he⟩ := Incidence.lists (incidence a) (p := fun _ => 1) (fun _ => one_pos)
  have eq (t) : incidence a (Incidence.integral (n t)) =
      incidence a (Incidence.integral (n none)) := (hi t).trans (hi none).symm
  let d := ∑ x, n none x
  refine ⟨d,n,sum_pos (fun _ _ => hn _ _) univ_nonempty,fun t => ⟨?_,?_,?_⟩,?_⟩
  rotate_left 3
  ·
    intro R _ _ f
    obtain ⟨w,hw⟩ := (incidence a).decompose f
    refine ⟨w none,fun e j => w (some ⟨e,j⟩),fun x => ?_⟩
    rw [he]
    simpa only [transpose] using hw x
  · rintro ⟨b,x⟩
    cases b
    · exact hn t x
    exact hn none x
  · rintro (_|_)
    · change ∑ x, n t x = ∑ x, n none x
      apply Nat.cast_injective (R := ℤ)
      simpa [incidence,Incidence.integral] using congrFun (eq t) none
    rfl
  intro e j
  change (∑ x, if a e x = j then n t x else 0) =
    ∑ x, if a e x = j then n none x else 0
  apply Nat.cast_injective (R := ℤ)
  simpa [incidence,Incidence.integral,Nat.cast_ite] using congrFun (eq t) (some ⟨e,j⟩)

end Holant.PhaseFlow.Local
