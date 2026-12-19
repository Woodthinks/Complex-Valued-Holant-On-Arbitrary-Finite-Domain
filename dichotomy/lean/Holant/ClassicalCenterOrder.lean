import Holant.ClassicalCenter

/-!
# The center at a finest register

Recognizable sectors refine the parent panel by actual available
orthogonal projectors. At a finest panel the parent labels index
the central simple summands bijectively.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  {E : I → Op X} {K : Op X} (M : Blocks X Y)

theorem sector_list : Sectors (block M) where
  adj i := by
    apply Matrix.PosSemidef.isHermitian
    apply Matrix.nonneg_iff_posSemidef.mp
    apply Frame.diagonal_nonneg
    intro t
    split <;> simp
  idem := block_diag M
  orth i j hij := (block_mul M i j).trans (ite_eq_right hij)
  live := block_live M

theorem atoms : Sectors (fun t : M.AB => M.L.unit t t) where
  adj t := M.L.unit_star _ _
  idem t := (M.L.unit_mul t t t t).trans (ite_eq_left rfl)
  orth s t h := (M.L.unit_mul s s t t).trans (ite_eq_right h)
  live t h := by
    have he := M.L.unit_trace t t
    rw [h,Matrix.trace_zero,ite_eq_left rfl] at he
    exact zero_ne_one he

theorem sector_support : SupportOf (Channel.left M.rho) (∑ i, block M i) := by
  have ht : (∑ i, block M i) = ∑ t : M.AB, M.L.unit t t := by
    rw [Fintype.sum_sigma]
    simp only [block_shared,Blocks.shared,Fintype.sum_prod_type]
  rw [ht,M.left_rho]
  exact (atoms M).support M.leftWeight M.leftWeight_ne

variable {M}

theorem total [DecidableEq X] (h : SupportOf (Channel.left M.rho) K) :
    ∑ i, block M i = K :=
  (sector_support M).unique (left_pos M.rho_pos) h

theorem parents [DecidableEq X] [DecidableEq Y] (h : Sectors E)
    (ht : ∑ i, E i = K) (hs : SupportOf (Channel.left M.rho) K)
    (hp : ∀ j, Compatible M.rho (E j)) (i : Fin M.n) :
    ∃ j, E j * block M i = block M i := by
  by_contra! hn
  have he (j : I) : E j * block M i = 0 :=
    (central (hp j) (h.idem j) i).resolve_right (hn j)
  have hz := (sector_list M).sum_fix i
  rw [total hs,← ht,Matrix.sum_mul] at hz
  exact block_live M i (hz.symm.trans (Finset.sum_eq_zero fun j _ => he j))

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {base : Bundle C} {S : Set (Gate base D)} {P : Placement C D X} {Q : Placement C D Y}
  [DecidableEq X] [DecidableEq Y]

omit [DecidableEq D] in
theorem same_center (h : Finest S P K E) (hs : SupportOf (Channel.left M.rho) K)
    (hp : ∀ j, Compatible M.rho (E j))
    (hg : (P.pair P).Allows S (Register.control (block M) (block M))) :
    ∃ e : Fin M.n ≃ I, ∀ i, E (e i) = block M i := by
  have hc : Panel S P K (block M) := ⟨sector_list M,total hs,hg⟩
  choose f hf using parents h.1.sectors h.1.total hs hp
  obtain ⟨hb,he⟩ := h.1.sectors.same (h.1.total.trans hc.total.symm) f hf (h.2 hc)
  exact ⟨Equiv.ofBijective f hb,he⟩

theorem certified {R : Op (X × Y)} (h : Finest S P K E) (H : Physical S)
    (hm : Matched R) (hg : (P.pair Q).Allows S R)
    (hs : SupportOf (Channel.left R) K) (hp : ∀ j, Compatible R (E j)) :
    ∃ (M : Blocks X Y) (_ : M.rho = R) (e : Fin M.n ≃ I), ∀ i, E (e i) = block M i := by
  obtain ⟨T,rfl,hg'⟩ := MatchedSpace.controlled H.adjoint hg hm
  obtain ⟨e,he⟩ := same_center h hs hp hg'
  exact ⟨T,rfl,e,he⟩

end Center

end Holant.Pauli

