import Holant.ClassicalRouteMarkPower
import Holant.ClassicalLiftUnit

/-! A block return need only permute the marks present in that block.
The alphabet factorial kills all of these local permutations without
requiring any compatibility between different blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Slot.Toral

open Matrix Holant.Channel
open scoped Classical ComplexOrder

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {M : Op X} {u : X → D}

omit [Fintype D] in
theorem Proportional.column_live [Nonempty X] (h : Proportional M) (y : X) : ∃ x, M x y ≠ 0 := by
  by_contra! hn
  have he := congrArg (fun A : Op X => A y y) h.factor.2.2
  simp only [Matrix.mul_apply,hn,mul_zero,Finset.sum_const_zero,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one] at he
  exact h.factor.1.ne' he.symm

omit [Fintype D] [DecidableEq X] in
theorem Matches.mark_permutation (h : Matches u u M) (hc : ∀ y, ∃ x, M x y ≠ 0) :
    ∃ σ : Equiv.Perm (Set.range u), ∀ x y, M x y ≠ 0 →
      (⟨u x,x,rfl⟩ : Set.range u) = σ ⟨u y,y,rfl⟩ := by
  classical
  let v : X → Set.range u := fun x => ⟨u x,x,rfl⟩
  let _ : Finite (Set.range u) := Set.finite_range _
  have hnext (d : Set.range u) : ∃ x y, v y = d ∧ M x y ≠ 0 := by
    obtain ⟨y,hy⟩ := d.property
    obtain ⟨x,hx⟩ := hc y
    exact ⟨x,y,Subtype.ext hy,hx⟩
  choose next prev hprev hM using hnext
  let σ : Set.range u → Set.range u := fun d => v (next d)
  have hi : Function.Injective σ := by
    intro a b e
    have e' : u (next a) = u (next b) := congrArg Subtype.val e
    have hw := (h _ _ _ _ (hM a) (hM b)).mp e'
    exact (hprev a).symm.trans ((Subtype.ext hw).trans (hprev b))
  refine ⟨Equiv.ofBijective σ ⟨hi,Finite.injective_iff_surjective.mp hi⟩,fun x y hxy => ?_⟩
  apply Subtype.ext
  change u x = u (next (v y))
  exact (h _ _ _ _ hxy (hM (v y))).mpr (congrArg Subtype.val (hprev (v y))).symm

theorem Matches.power_fixes (h : Matches u u M) (hc : ∀ y, ∃ x, M x y ≠ 0) :
    ∀ x y, (M ^ (Fintype.card D).factorial) x y ≠ 0 → u x = u y := by
  obtain ⟨σ,hσ⟩ := h.mark_permutation hc
  let v : X → Set.range u := fun x => ⟨u x,x,rfl⟩
  let _ : Finite (Set.range u) := Set.finite_range _
  let _ : Fintype (Set.range u) := Fintype.ofFinite _
  have hk : Fintype.card (Set.range u) ≤ Fintype.card D :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpow : σ ^ (Fintype.card (Set.range u)).factorial = 1 := by
    rw [← Fintype.card_perm]
    exact pow_card_eq_one
  have hp : σ ^ (Fintype.card D).factorial = 1 := by
    obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial hk
    rw [hr,pow_mul,hpow,one_pow]
  intro x y hxy
  have he := Route.maps_marks_pow v σ M hσ _ x y hxy
  rw [hp,Equiv.Perm.one_apply] at he
  exact congrArg Subtype.val he

end Holant.Pauli.Slot.Toral
