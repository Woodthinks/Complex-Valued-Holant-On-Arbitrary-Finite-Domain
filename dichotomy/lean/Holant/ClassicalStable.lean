import Holant.ClassicalFinest

/-!
# Stability of complete local lists

A complete list tested against the finest panel can only use whole
blocks or produce zero. Every branch meets this requirement, including
those incompatible with the rest of the instance.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Conditional

variable {C D A X I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype A] [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {P : Placement C D A} {Q : Placement C D X} {K : Op X}
  {E : I → Op A} {F : J → Op X} {M : I → Op X}

theorem Finest.same_block (h : Finest S Q K F) (hp : ∀ i, (M i).PosSemidef)
    (hc : Covers K M) (hg : Copied S Q (supports hp)) (parent : I → J)
    (hs : ∀ i, F (parent i) * M i = M i) (i : I) (hi : M i ≠ 0) :
    supports hp i = F (parent i) := by
  have hk : Panel S Q K (named (supports hp)) :=
    ⟨hg.sectors,hc.total hp hg.sectors,hg.equality⟩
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

variable [DecidableEq A] [DecidableEq I]
  [DecidableEq D] [Nonempty D]

theorem Finest.full (h : Finest S Q K F) (H : Physical S) (k : Sectors E)
    (hp : ∀ i, (M i).PosSemidef) (hg : (P.pair Q).Allows S (Register.control E M))
    (hc : Covers K M) (parent : I → J) (hs : ∀ i, F (parent i) * M i = M i)
    (i : I) (hi : M i ≠ 0) : powerAt (hp i) 0 = F (parent i) :=
  h.same_block hp hc (copy_supports H k hp hg).1 parent hs i hi

end Conditional

end Holant.Pauli

