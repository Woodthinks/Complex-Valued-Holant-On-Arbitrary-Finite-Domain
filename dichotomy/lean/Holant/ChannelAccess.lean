import Holant.ChannelImage
import Holant.RankPrescribed

/-!
# Availability of a class selector

The selector lives on the original product of wires. This result chooses
two ordinary representatives N and M, one for each side of a prescribed
rank return A. Only that return requires an interpolation step. The
operator N A M has the desired image and kernel, and is a unit on the
selected image.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]


open Rank

variable [Fintype X] [DecidableEq X]
variable {R : Submonoid (Op X)} {S : Supply I} {E F : I → Op X} {A P : Op X}

/-- A classical table obtained from any two admissible operators by
projecting the two ends and taking a cross-Gram entry. -/
def Observe (R : Submonoid (Op X)) (S : Supply I) (E : I → Op X) : Prop :=
  ∀ {M N : Op X}, Seen R M → Seen R N → cross E M N ∈ S.gates

def WithAdjoints (R : Submonoid (Op X)) : Prop :=
  ∀ M ∈ R, Seen R Mᴴ

theorem WithAdjoints.adj (h : WithAdjoints R) (ha : Seen R A) : Seen R Aᴴ := by
  apply cone_mono _ (adjoint_dense ha)
  rintro _ ⟨_,⟨M,hm,rfl⟩,rfl⟩
  exact h M hm

theorem Joint.mask_ne [Nonempty I] (j : Joint E F) (S : Supply I) : mask S E F ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro he
  exact (j.left_active S).nz i (by rw [he,Matrix.mul_zero])

theorem Joint.force (j : Joint E F) (o : Observe R S E) (o' : Observe R S F)
    (hP : P = mask S E F) (hn : P ≠ 0)
    (ha : Through P A) (hr : A.rank ≤ P.rank)
    (ha' : Seen R A) (hc : Seen R P) {L : Set (Op X)}
    (hl : ∀ M ∈ L, Seen R M) (hd : tab P ∈ cone (tab '' L)) :
    ∃ N ∈ L, Through P (N*A) ∧ P*(N*A) = N*A := by
  subst P
  have hp := j.mask_idem S
  obtain ⟨T,ht,hs,N,hN,hu,hv⟩ := stable_lift hp hn ha hd
  have hSeen : ∀ m ∈ T, Seen R (mat m) := by
    intro m hm
    obtain ⟨a,_,⟨_,⟨B,hB,hB',rfl⟩,rfl⟩,rfl⟩ := ht hm
    exact cone_smul (Seen.normal hp hc ((hl _ hB).mul ha') hB') a
  have hJ := Seen.normal hp hc ((hl _ hN).mul ha') hu
  have h₁ (a b : I) := hs.no_leak (i := a) (j := b) j.first (j.left_active S) (normal_left hp hu) hv
    (fun m hm => o hJ (hSeen m hm))
  have h₂ (a b : I) := hs.no_leak (i := a) (j := b) j.second (j.right_active S) (normal_left hp hu) hv
    (fun m hm => o' hJ (hSeen m hm))
  have he := j.rigid (normal_left hp hu) (normal_right hp hu)
    h₁ h₂
  refine ⟨N,hN,hu,?_⟩
  rw [← he]
  exact normal_fix hp hu ((rank_mul_le_right _ _).trans hr)

/-- Two-sided alignment, stated before interpolation. -/
theorem availability (j : Joint E F) (o : Observe R S E) (o' : Observe R S F)
    (hadj : WithAdjoints R) (hP : P = mask S E F) (hn : P ≠ 0)
    (ha : Through P A) (hr : A.rank ≤ P.rank)
    (ha' : Seen R A) (hc : Seen R P) :
    ∃ N ∈ R, ∃ M ∈ R, P * (N*A*M) = N*A*M ∧ (N*A*M) * P = N*A*M ∧
      Through P (N*A*M) := by
  have hp : P * P = P := hP.symm ▸ j.mask_idem S
  have hph : Pᴴ = P := hP.symm ▸ j.mask_adj S
  obtain ⟨N,hN,hu,hl⟩ := j.force o o' hP hn ha hr ha' hc (L := R)
    (fun _ hm => seen hm) hc
  have hd := adjoint_dense hc
  rw [hph] at hd
  obtain ⟨_,⟨M,hM,rfl⟩,ht,hk⟩ := j.force o o' hP hn (through_adj hph ha)
    (by rw [rank_conjTranspose]; exact hr) (hadj.adj ha') hc
    (fun _ hm => by obtain ⟨U,hU,rfl⟩ := hm; exact hadj U hU) hd
  have hh := through_adj hph ht
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hh
  have hm := congrArg Matrix.conjTranspose hk
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hph] at hm
  refine ⟨N,hN,M,hM,?_,?_,through_join hp ha hr hu hh⟩
  · rw [← Matrix.mul_assoc,hl]
  · rw [Matrix.mul_assoc N A M,Matrix.mul_assoc N (A*M),hm]

theorem prescribed_selector (K : Type) [Field K] [CharZero K] [Algebra K ℂ]
    [FiniteDimensional ℚ K] (hs : Over K (R : Set (Op X)))
    (j : Joint E F) (o : Observe R S E) (o' : Observe R S F)
    (hadj : WithAdjoints R) (hP : P = mask S E F) (hn : P ≠ 0) (hc : Seen R P) :
    ∃ A ∈ R, Step (R : Set (Op X)) A (A*P*A) ∧ ∃ N ∈ R, ∃ M ∈ R,
      let B := N*(A*P*A)*M
      P*B = B ∧ B*P = B ∧ Through P B := by
  have hp : P * P = P := hP.symm ▸ j.mask_idem S
  obtain ⟨A,hA,hstep,ha,hr⟩ := Rank.prescribed K R hs hp hn hc
  exact ⟨A,hA,hstep,availability j o o' hadj hP hn ha hr.le
    (((seen hA).mul hc).mul (seen hA)) hc⟩

end Holant.Channel.Register