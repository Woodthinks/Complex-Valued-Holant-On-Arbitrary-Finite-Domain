import Holant.ClassicalLicensed

/-!
# Full ranks and centers in a licensed register

A tested local refinement of a licensed register can split no
projector if its support or center replays at every lift.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay

open Conditional Center MatchedSpace

variable {α C D X Y I J B : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {A : Audience α D}
  [Fintype X] [DecidableEq X] [Fintype Y] [Fintype I] [Fintype J]
  {P : Placement C D X} {Q : Placement C D Y} {K : Op X}
  {R : Placement α D X} {T : Placement α D Y} {e : X ≃ Y}
  {E : I → Op X} {F : J → Op X}


theorem Licensed.same_block (h : Licensed A R S P K F) {M : I → Op X}
    (hp : ∀ i, (M i).PosSemidef) (hc : Covers K M) (hg : Copied S P (supports hp))
    (ha : ∀ i, A.single R (supports hp i)) (parent : I → J)
    (hs : ∀ i, F (parent i) * M i = M i) (i : I) (hi : M i ≠ 0) :
    supports hp i = F (parent i) := by
  have hk : RegisterAt A R S P K (named (supports hp)) := by
    refine ⟨⟨hg.sectors,hc.total hp hg.sectors,hg.equality⟩,fun p => ?_⟩
    obtain ⟨t,ht⟩ := named_exists p
    rw [← ht]
    exact ha t
  have hu (p : Name (supports hp)) : ∃ j, F j * named (supports hp) p = named (supports hp) p := by
    obtain ⟨t,ht⟩ := named_exists p
    rw [← ht]
    exact ⟨parent t,support_fixed (hp t) (hs t)⟩
  have hn : supports hp i ≠ 0 := by
    intro hz
    have he := (powerAt_support (hp i)).fixed
    change supports hp i * M i = M i at he
    rw [hz,Matrix.zero_mul] at he
    exact hi he.symm
  let q : Name (supports hp) := ⟨Set.rangeFactorization _ i,hn⟩
  exact (h.fixed hk hu q (i := parent i) (support_fixed (hp i) (hs i))).symm

theorem Licensed.same_center [DecidableEq Y] (h : Licensed A R S P K E) {M : Blocks X Y}
    (hs : SupportOf (Channel.left M.rho) K)
    (hp : ∀ j, Compatible M.rho (E j))
    (hg : (P.pair P).Allows S (Register.control (block M) (block M)))
    (ha : ∀ j, A.single R (block M j)) :
    ∃ e : Fin M.n ≃ I, ∀ i, E (e i) = block M i := by
  have hc : RegisterAt A R S P K (block M) := ⟨⟨sector_list M,total hs,hg⟩,ha⟩
  choose f hf using parents h.sectors h.total hs hp
  obtain ⟨hb,he⟩ := h.sectors.same (h.total.trans hc.total.symm) f hf (h.largest hc)
  exact ⟨Equiv.ofBijective f hb,he⟩

end Replay

end Holant.Pauli

