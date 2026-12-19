import Holant.ClassicalReplica

/-!
# Simultaneous physical and arithmetic registers

A register has two independent witnesses. Its equality test is an
ordinary available gate. Each of its projectors can also be recovered
in every local arithmetic context of this incidence. Maximality is
taken among the registers satisfying both requirements.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay

open Conditional Center MatchedSpace

variable {α C D X Y I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {A : Audience α D}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : Placement C D X} {Q : Placement C D Y} {K : Op X}
  {R : Placement α D X} {T : Placement α D Y} {e : X ≃ Y}
  {E : I → Op X} {F : J → Op X}

structure RegisterAt (A : Audience α D) (R : Placement α D X) (S : Set (Gate G D))
    (P : Placement C D X) (K : Op X) (E : I → Op X) : Prop extends Panel S P K E where
  has : ∀ i, A.single R (E i)

structure Licensed (A : Audience α D) (R : Placement α D X) (S : Set (Gate G D))
    (P : Placement C D X) (K : Op X) (E : I → Op X) : Prop extends RegisterAt A R S P K E where
  largest : ∀ {J : Type} [Fintype J] {F : J → Op X},
    RegisterAt A R S P K F → Fintype.card J ≤ Fintype.card I

theorem RegisterAt.maximal (h : RegisterAt A R S P K E) :
    ∃ (J : Type) (_ : Fintype J) (F : J → Op X), Licensed A R S P K F := by
  let p := fun n : ℕ => ∃ (L : Type) (_ : Fintype L) (U : L → Op X),
    RegisterAt A R S P K U ∧ Fintype.card L = n
  have hp : p (Fintype.card I) := ⟨I,inferInstance,E,h,rfl⟩
  obtain ⟨J,hJ,F,hf,hn⟩ := Nat.findGreatest_spec h.sectors.bound hp
  refine ⟨J,hJ,F,hf,?_⟩
  intro L hL U hu
  rw [hn]
  exact Nat.le_findGreatest hu.sectors.bound (show p _ from ⟨L,hL,U,hu,rfl⟩)

theorem Licensed.fixed (h : Licensed A R S P K E) (k : RegisterAt A R S P K F)
    (hf : ∀ j, ∃ i, E i * F j = F j) (j : J) {i : I} (hi : E i * F j = F j) :
    E i = F j := by
  choose f hf using hf
  have hb := h.sectors.same (h.total.trans k.total.symm) f hf (h.largest k)
  rw [h.sectors.under_unique (k.sectors.live j) hi (hf j),hb.2]

theorem RegisterAt.turn (h : RegisterAt A R S P K E) (he : Placement.Order P.dual Q e)
    (ha : A.DualAt R T e) :
    RegisterAt A T S Q (mirror e K) (fun i => mirror e (E i)) :=
  ⟨h.toPanel.turn he,fun i => ha.one (h.has i)⟩

theorem Licensed.turn (h : Licensed A R S P K E) (he : Placement.Order P.dual Q e)
    (ha : A.DualAt R T e) (hb : A.DualAt T R e.symm) :
    Licensed A T S Q (mirror e K) (fun i => mirror e (E i)) := by
  refine ⟨h.toRegisterAt.turn he ha,?_⟩
  intro J _ F hf
  have hs := dual_order he.inverse
  rw [double_dual] at hs
  have ht := hf.turn hs hb
  rw [mirror_back] at ht
  exact h.largest ht

theorem first (hk : Kᴴ = K) (hi : K * K = K) (hn : K ≠ 0) (hg : P.Allows S K)
    (ha : A.single R K) : RegisterAt A R S P K (fun _ : Unit => K) :=
  ⟨Conditional.singleton hk hi hn hg,fun _ => ha⟩

end Replay

end Holant.Pauli

