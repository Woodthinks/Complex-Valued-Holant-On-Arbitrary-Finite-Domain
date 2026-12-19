import Holant.ClassicalMirror

/-!
# Physical block coordinates

A panel carries explicit inclusion matrices and a label order.
On a reversed wire the same numerical labels are retained and the
inclusions are conjugated. Completeness refers to the physical
support, not to an auxiliary ambient extension.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {X Y I J C D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {E : I → Op X} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {Q : Placement C D X} {K : Op X}

omit [Fintype I] [Fintype J] in
theorem Sectors.rename (h : Sectors E) (e : J ≃ I) : Sectors (E ∘ e) :=
  ⟨fun i => h.adj (e i),fun i => h.idem (e i),fun _ _ hij => h.orth _ _ (e.injective.ne hij),
    fun i => h.live (e i)⟩

theorem Panel.rename (h : Panel S Q K E) (e : J ≃ I) : Panel S Q K (E ∘ e) where
  sectors := h.sectors.rename e
  total := (e.sum_comp E).trans h.total
  gate := by
    have he : Register.control (E ∘ e) (E ∘ e) = Register.control E E :=
      e.sum_comp (fun i => E i ⊗ₖ E i)
    rw [he]
    exact h.gate

theorem Finest.rename (h : Finest S Q K E) (e : J ≃ I) : Finest S Q K (E ∘ e) :=
  ⟨h.1.rename e,fun k => (h.2 k).trans_eq (Fintype.card_congr e).symm⟩

def Basis.turn (M : Basis E) (e : X ≃ Y) : Basis (fun i => mirror e (E i)) where
  n := M.n
  inc i := Sites.reverse e (M.inc i)
  iso i := Sites.reverse_iso e (M.iso i)
  proj i := by rw [Sites.reverse_proj,M.proj]; rfl
  live := M.live

structure Coordinates (S : Set (Gate G D)) (Q : Placement C D X) (K : Op X) where
  n : ℕ
  E : Fin n → Op X
  finest : Finest S Q K E
  frame : Basis E

theorem coordinates (hk : Kᴴ = K) (hi : K * K = K) (hn : K ≠ 0) (hg : Q.Allows S K) :
    Nonempty (Coordinates S Q K) := by
  classical
  obtain ⟨J,hJ,F,hf⟩ := (singleton hk hi hn hg).maximal
  let e := (Fintype.equivFin J).symm
  exact ⟨⟨_,_,hf.rename e,(hf.1.sectors.rename e).basis⟩⟩

namespace Coordinates

variable (M : Coordinates S Q K)

def dual {R : Placement C D Y} {e : X ≃ Y} (he : Placement.Order Q.dual R e) :
    Coordinates S R (mirror e K) :=
  ⟨M.n,_,M.finest.turn he,M.frame.turn e⟩

theorem size : M.n ≤ Fintype.card X :=
  (Fintype.card_fin _).symm.trans_le M.finest.1.sectors.bound

theorem sum : M.frame.U * M.frame.Uᴴ = K := by
  refine Eq.trans ?_ M.finest.1.total
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_sigma,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← M.frame.proj i]
  rfl

theorem dimension : Fintype.card M.frame.Index = K.rank := by
  refine Eq.trans ?_ (congrArg Matrix.rank M.sum)
  have hi := M.frame.isometry M.finest.1.sectors
  refine le_antisymm ?_ ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  have he : M.frame.Uᴴ * (M.frame.U * M.frame.Uᴴ) * M.frame.U = 1 := by
    rw [← Matrix.mul_assoc,hi,Matrix.one_mul,hi]
  rw [← Matrix.rank_one (R := ℂ) (n := M.frame.Index),← he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Coordinates

end Conditional

end Holant.Pauli

