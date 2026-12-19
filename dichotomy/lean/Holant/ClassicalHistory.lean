import Holant.ClassicalArrayReplay
import Holant.ClassicalSignal

/-!
# Ordinary gates at a fixed classical history

Membership records a controlled family on the entire original
register, with one specified entry. No individual projector has to
be available outside such a family. The release theorem supplies
the positive test on the specified entry.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

structure History {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
    {G : Bundle C} (S : Set (Gate G D)) where
  A : Type
  J : Type
  [size : Fintype A]
  [check : DecidableEq A]
  [entries : Fintype J]
  P : Placement C D A
  E : J → Op A
  code : Display.Code S P E
  val : J

attribute [instance] History.size History.check History.entries

namespace History

open Conditional

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [Fintype Y] [Fintype Z]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}
  {h : History S} {M N : Op X} {R : Op Y}

def Has (h : History S) (P : Placement C D X) (M : Op X) :=
  ∃ W : h.J → Op X, (h.P.pair P).Allows S (Register.control h.E W) ∧ W h.val = M

theorem has (h : History S) :
    h.Has h.P (h.E h.val) := ⟨h.E,h.code.copy,rfl⟩

omit [Fintype X] in
theorem Has.smul (hm : h.Has P M) (c : ℂ) : h.Has P (c • M) := by
  obtain ⟨L,hg,rfl⟩ := hm
  refine ⟨fun i => c • L i,?_,rfl⟩
  have he : Register.control h.E (fun i => c • L i) = c • Register.control h.E L := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_left_comm]
  rw [he]
  exact OpenCone.smul hg c

theorem Has.mul (hm : h.Has P M) (hn : h.Has P N) : h.Has P (M * N) := by
  obtain ⟨L,hl,rfl⟩ := hm
  obtain ⟨K,hk,rfl⟩ := hn
  exact ⟨fun i => L i * K i,by rw [← h.code.sectors.mul]; exact hl.mul hk,rfl⟩

omit [Fintype X] [Fintype Y] in
theorem Has.move {e : Y ≃ X} (hm : h.Has P M) (he : Placement.Order Q P e) :
    h.Has Q (M.submatrix e e) := by
  obtain ⟨L,hl,rfl⟩ := hm
  exact ⟨_,Slot.Spread.repack he hl,rfl⟩

omit [Fintype X] in
theorem Has.left {V : Op (X × Y)} (hm : h.Has (P.pair Q) V) :
    h.Has P (Channel.left V) := by
  obtain ⟨L,hl,rfl⟩ := hm
  exact ⟨_,Slot.Spread.close hl,rfl⟩

omit [Fintype X] [Fintype Y] in
theorem Has.reverse {V : Op (X × Y)} (hm : h.Has (P.pair Q) V) :
    h.Has (P.pair Q.dual) (Register.reverseLast V) := by
  obtain ⟨L,hl,rfl⟩ := hm
  have hv := (assoc h.P P Q.dual).inverse.move (((assoc h.P P Q).move hl).reverse)
  refine ⟨fun i => Register.reverseLast (L i),?_,rfl⟩
  have he : Register.control h.E (fun i => Register.reverseLast (L i)) =
      (Register.reverseLast ((Register.control h.E L).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext ⟨a,x,y⟩ ⟨b,u,v⟩
    simp only [Register.control,Register.reverseLast,Matrix.submatrix_apply,
      Matrix.sum_apply,Matrix.kronecker_apply,Matrix.of_apply,
      Equiv.prodAssoc_symm_apply,Equiv.prodAssoc_apply]
  rw [he]
  exact hv

variable [DecidableEq D] [Nonempty D]

omit [Fintype X] in
theorem constant (h : History S) (H : Physical S) (hm : P.Allows S M) : h.Has P M := by
  refine ⟨fun _ => M,?_,rfl⟩
  have he := (h.code.one H).pair hm
  rw [Display.diag_one] at he
  have hv : Register.control h.E (fun _ => M) = (∑ i, h.E i) ⊗ₖ M := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  rw [hv]
  exact he

omit [Fintype X] in
theorem one (h : History S) (H : Physical S) (P : Placement C D X) [DecidableEq X] : h.Has P 1 :=
  h.constant H (Placement.allows_one H.identity H.ports)

omit [Fintype X] [Nonempty D] in
theorem Has.adjoint (hm : h.Has P M) (H : Physical S) : h.Has P Mᴴ := by
  obtain ⟨L,hl,rfl⟩ := hm
  refine ⟨fun i => (L i)ᴴ,?_,rfl⟩
  rw [← Register.control_adj _ _ h.code.sectors.adj]
  exact hl.adjoint H.adjoint

variable [DecidableEq X] [DecidableEq Y]

theorem Has.pair (hm : h.Has P M) (H : Physical S) (hr : h.Has Q R) :
    h.Has (P.pair Q) (M ⊗ₖ R) := by
  obtain ⟨L,hl,rfl⟩ := hm
  obtain ⟨K,hk,rfl⟩ := hr
  exact ⟨_,fiber H h.code.sectors hl hk,rfl⟩

theorem Has.pass {V : Op (X × Y)} (hm : h.Has (P.pair Q) V) (H : Physical S) :
    Reader.Pass V := by
  obtain ⟨L,hl,rfl⟩ := hm
  exact selected H h.code.sectors h.code.copy hl h.val

omit [DecidableEq D] [Nonempty D] in
theorem power_eq (hp : M.PosSemidef) (hn : N.PosSemidef) (e : M = N) (t : ℝ) :
    powerAt hp t = powerAt hn t := by subst N; rfl

theorem Has.power (hm : h.Has P M) (H : Physical S) (hp : M.PosSemidef) (t : ℝ) :
    h.Has P (powerAt hp t) := by
  obtain ⟨L,hl,rfl⟩ := hm
  have hg := hl.mul (hl.adjoint H.adjoint)
  rw [Register.control_adj _ _ h.code.sectors.adj,h.code.sectors.mul] at hg
  have hk (j : h.J) : (L j * (L j)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hr := powered H h.code.sectors hk hg (1/2)
  have he : powerAt (hk h.val) (1/2) = L h.val := by
    rw [powerAt_root]
    exact (CFC.sqrt_eq_iff _ _ (hk _).nonneg hp.nonneg).mpr (by rw [hp.isHermitian.eq])
  have hu (i : h.J) : (powerAt (hk i) (1/2)).PosSemidef := powerAt_pos (hk i) (1/2)
  have hf := powered (P := h.P) (Q := P) (M := fun i => powerAt (hk i) (1/2))
    H h.code.sectors hu hr t
  exact ⟨fun i => powerAt (hu i) t,hf,power_eq (hu h.val) hp he t⟩

end History

end Holant.Pauli

