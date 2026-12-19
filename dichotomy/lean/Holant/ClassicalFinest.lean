import Holant.ClassicalComplete

/-!
# Finest available sector decompositions

The number of nonzero sectors on a wire is at most its dimension.
A finest available list therefore exists for every supported physical
wire. Any complete refinement of such a list has identical projectors
up to the bijection between the two label sets.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Conditional

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {E : I → Op X} {F : J → Op X}

theorem Sectors.bound (h : Sectors E) : Fintype.card I ≤ Fintype.card X := by
  let U := h.basis
  let l : I → U.Index := fun i => ⟨i,⟨0,U.live i⟩⟩
  have hi : Function.Injective l := Function.LeftInverse.injective (g := Sigma.fst) (fun _ => rfl)
  refine (Fintype.card_le_of_injective l hi).trans ?_
  rw [← Matrix.rank_one (R := ℂ) (n := U.Index),← U.isometry h]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

omit [Fintype I] in
theorem Sectors.under_unique (h : Sectors E) {P : Op X} (hp : P ≠ 0)
    {i j : I} (hi : E i * P = P) (hj : E j * P = P) : i = j := by
  by_contra hn
  have hz : E i * (E j * P) = 0 := by rw [← Matrix.mul_assoc,h.orth _ _ hn,Matrix.zero_mul]
  exact hp (by rwa [hj,hi] at hz)

theorem Sectors.refining (h : Sectors E) (he : ∑ i, E i = ∑ j, F j)
    (f : J → I) (hf : ∀ j, E (f j) * F j = F j) (i : I) :
    ∑ j, (if f j = i then F j else 0) = E i := by
  have hz := h.fix_sum i
  rw [he,Matrix.mul_sum] at hz
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  next hj => rw [← hj,hf]
  next hj =>
    have hr : E i * (E (f j) * F j) = 0 := by
      rw [← Matrix.mul_assoc,h.orth _ _ (Ne.symm hj),Matrix.zero_mul]
    exact (by rwa [hf] at hr : E i * F j = 0).symm

theorem Sectors.same (h : Sectors E) (he : ∑ i, E i = ∑ j, F j)
    (f : J → I) (hf : ∀ j, E (f j) * F j = F j) (hn : Fintype.card J ≤ Fintype.card I) :
    Function.Bijective f ∧ ∀ j, E (f j) = F j := by
  have hs : Function.Surjective f := by
    intro i
    by_contra! he'
    apply h.live i
    rw [← h.refining he f hf i]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (he' j)
  have hb := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs,le_antisymm hn (Fintype.card_le_of_surjective f hs)⟩
  refine ⟨hb,fun j => ?_⟩
  rw [← h.refining he f hf,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),ite_eq_left rfl]
  exact fun i _ hij => ite_eq_right fun he => hij (hb.1 he)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {Q : Placement C D X} {K : Op X}

structure Panel (S : Set (Gate G D)) (Q : Placement C D X)
    (K : Op X) (E : I → Op X) : Prop where
  sectors : Sectors E
  total : ∑ i, E i = K
  gate : (Q.pair Q).Allows S (Register.control E E)

def Finest (S : Set (Gate G D)) (Q : Placement C D X)
    (K : Op X) (E : I → Op X) : Prop :=
  Panel S Q K E ∧ ∀ {J : Type} [Fintype J] {F : J → Op X},
    Panel S Q K F → Fintype.card J ≤ Fintype.card I

theorem Panel.maximal (h : Panel S Q K E) :
    ∃ (J : Type) (_ : Fintype J) (F : J → Op X), Finest S Q K F := by
  let p := fun n : ℕ => ∃ (L : Type) (_ : Fintype L) (U : L → Op X), Panel S Q K U ∧ Fintype.card L = n
  have hp : p (Fintype.card I) := ⟨I,inferInstance,E,h,rfl⟩
  obtain ⟨J,hJ,F,hf,hn⟩ := Nat.findGreatest_spec h.sectors.bound hp
  refine ⟨J,hJ,F,hf,?_⟩
  intro L hL U hu
  rw [hn]
  exact Nat.le_findGreatest hu.sectors.bound (show p _ from ⟨L,hL,U,hu,rfl⟩)

theorem Finest.fixed (h : Finest S Q K E) (k : Panel S Q K F)
    (hf : ∀ j, ∃ i, E i * F j = F j) (j : J) {i : I} (hi : E i * F j = F j) :
    E i = F j := by
  choose f hf using hf
  have he := h.1.total.trans k.total.symm
  have hb := h.1.sectors.same he f hf (h.2 k)
  rw [h.1.sectors.under_unique (k.sectors.live j) hi (hf j),hb.2]

theorem singleton (hk : Kᴴ = K) (hi : K * K = K) (hn : K ≠ 0) (hg : Q.Allows S K) :
    Panel S Q K (fun _ : Unit => K) where
  sectors := ⟨fun _ => hk,fun _ => hi,fun i j h => (h (Subsingleton.elim i j)).elim,fun _ => hn⟩
  total := by rw [Fintype.sum_unique]
  gate := by rw [Register.control,Fintype.sum_unique]; exact hg.pair hg

end Conditional

end Holant.Pauli

