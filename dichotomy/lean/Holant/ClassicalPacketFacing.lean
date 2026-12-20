import Holant.ClassicalPacketLineProduct
import Holant.ScalarBookDouble

/-! Local incidence reads in the two orientations of an edge. A packet
at the opposite endpoint is transposed on the matrix wire, hence its
operator is the entrywise conjugate. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Cook.Directed
open scoped Classical

variable {C D I J X : Type} {P Q : Placement C D D} {b : Bool}

def faceMatrix (b : Bool) (A : Channel.Op X) := if b then Aᵀ else A

def faceAction (b : Bool) (A : Channel.Op X) := if b then A.map star else A

theorem faceMatrix_outer (b : Bool) (w : ℂ) (A : Channel.Op D) :
    faceMatrix b (w • Channel.outer A) = w • Channel.outer (faceAction b A) := by
  cases b with
  | false => rfl
  | true =>
    ext ⟨i,j⟩ ⟨k,l⟩
    change w * (A k l * star (A i j)) = w * (star (A i j) * star (star (A k l)))
    rw [star_star,mul_comm (A k l)]

theorem Faces.direct (h : Faces P Q false) :
    Placement.Order (Pauli.Physical.matrices P) (Pauli.Physical.matrices Q) (Equiv.refl _) := by
  have ord : Placement.Order P Q (Equiv.refl _) := h
  exact ord.parallel (dual_order ord)

theorem Faces.reversed (h : Faces P Q true) :
    Placement.Order (Pauli.Physical.matrices P).dual (Pauli.Physical.matrices Q) (Equiv.refl _) := by
  obtain ⟨p,hp⟩ := h
  have ord : Placement.Order P.dual Q (Equiv.refl _) := by
    refine ⟨p,fun x y => ?_⟩
    exact (hp x y).trans (congrArg P.basis (P.exit_flip x y)).symm
  rw [Pauli.Physical.matrices,Pauli.Physical.dual_pair]
  exact ord.parallel (dual_order ord)

variable [Fintype C] [DecidableEq C] [Fintype D] [Fintype I] [Fintype J]
  {G : Bundle C} {S : Set (Gate G D)} {B : I → Channel.Op (D × D)}
  {R : Placement C D X} {E : J → Channel.Op X} {x : J → I}

theorem Faces.code (h : Faces P Q b)
    (code : Code S (Pauli.Physical.matrices P) B) :
    Code S (Pauli.Physical.matrices Q) (faceMatrix b ∘ B) := by
  cases b with
  | false =>
    exact ⟨code.sectors,(h.direct.inverse.parallel h.direct.inverse).move code.copy⟩
  | true =>
    have hg := allows_dual code.copy
    rw [Pauli.Physical.dual_pair] at hg
    have ctl := (h.reversed.inverse.parallel h.reversed.inverse).move hg
    have formula := mirror_control (Equiv.refl (D × D)) B
    refine ⟨code.sectors.turn (Equiv.refl _),?_⟩
    rw [← formula] at ctl
    exact ctl

omit [Fintype I] in
theorem Faces.read (h : Faces P Q b)
    (read : Reads S R E (Pauli.Physical.matrices P) B x) :
    Reads S R E (Pauli.Physical.matrices Q) (faceMatrix b ∘ B) x := by
  cases b with
  | false => exact ((same R).parallel h.direct.inverse).move read
  | true => exact read.mirror h.reversed

end Holant.Many.Local
