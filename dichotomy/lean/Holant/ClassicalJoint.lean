import Holant.ClassicalCompatible

/-!
# Central decomposition of the joint controlled cut

The left support of a positive weighted sum of all local branch
marginals is exactly the span of their supports. Retaining the labels
on the right therefore realizes every original block on the left.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace

variable {X Y A I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]
  {K : Op X}

theorem weighted {T : I → Op X} (h : Covers K T) (hp : ∀ i, (T i).PosSemidef)
    {w : I → ℂ} (hw : ∀ i, 0 < w i) :
    SupportOf (∑ i, w i • T i) K where
  hermitian := h.herm
  fixed := by simp only [Matrix.mul_sum,Matrix.mul_smul,h.within]
  kernel B hb := by
    have ht : ∑ i, w i * trace (Bᴴ * T i * B) = 0 := by
      have he := congrArg (fun H : Op X => trace (Bᴴ * H)) hb
      simpa only [Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_zero,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.trace_zero,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
        Matrix.mul_assoc] using he
    have hk (i : I) : T i * B = 0 := by
      have hn (j : I) := ((hp j).conjTranspose_mul_mul_same B).trace_nonneg
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (hn j))).mp ht i (Finset.mem_univ _)
      have hz : trace (Bᴴ * T i * B) = 0 := (mul_eq_zero.mp hi).resolve_left (hw i).ne'
      have hr : root (T i) * B = 0 := by
        apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
        rw [Matrix.conjTranspose_mul,root_star,Matrix.mul_assoc,← Matrix.mul_assoc (root _),
          root_sq (hp i),← Matrix.mul_assoc,hz]
      calc
        _ = root (T i) * (root (T i) * B) := by rw [← Matrix.mul_assoc,root_sq (hp i)]
        _ = _ := by rw [hr,Matrix.mul_zero]
    have hs := h.span (1 + Bᴴ) (fun i => by
      have ha := congrArg Matrix.conjTranspose (hk i)
      rw [Matrix.conjTranspose_mul,(hp i).isHermitian.eq,Matrix.conjTranspose_zero] at ha
      rw [Matrix.add_mul,Matrix.one_mul,ha,add_zero])
    rw [Matrix.add_mul,Matrix.one_mul,add_eq_left] at hs
    have he := congrArg Matrix.conjTranspose hs
    rwa [Matrix.conjTranspose_mul,h.herm,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at he

omit [DecidableEq X] in
theorem scale_support {L : Op X} (hs : SupportOf L K) {c : ℂ} (hc : c ≠ 0) :
    SupportOf (c • L) K :=
  ⟨hs.hermitian,by rw [Matrix.mul_smul,hs.fixed],fun B hb => hs.kernel B (by
    rw [Matrix.smul_mul] at hb
    exact (smul_eq_zero.mp hb).resolve_left hc)⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem scale_compatible {R : Op (X × Y)} (h : Compatible R K) (c : ℂ) :
    Compatible (c • R) K := by
  refine ⟨fun D => ?_,?_⟩
  · rw [contraction_smul,Matrix.mul_smul,Matrix.smul_mul,h.1]
  obtain ⟨D,hD⟩ := h.2
  exact ⟨D,by rw [left_smul,Matrix.mul_smul,hD,contraction_smul]⟩

variable {E : I → Op A} {R : I → Op (X × Y)} {F : J → Op X} {parent : I → J}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {base : Bundle C} {S : Set (Gate base D)}
  {P : Placement C D A} {Q : Placement C D X} {U : Placement C D Y}

theorem joint (H : Physical S) (h : Sectors E) (k : Finest S Q K F)
    (hp : ∀ i, (R i).PosSemidef)
    (hs : ∀ i, F (parent i) * Channel.left (R i) = Channel.left (R i))
    (hv : (P.pair (Q.pair U)).Allows S (Register.control E R))
    (hm : Covers K (fun i => Channel.left (R i))) (hn : K ≠ 0) :
    ∃ (M : Blocks X (A × Y)) (c : ℂ), c ≠ 0 ∧ M.rho = c • retain E R ∧
      ∃ e : Fin M.n ≃ J, ∀ i, F (e i) = block M i := by
  have hc : SupportOf (Channel.left (retain E R)) K := by
    rw [left_retain]
    exact weighted hm (fun i => left_pos (hp i)) h.strict
  have hl : retain E R ≠ 0 := by
    intro hz
    have he := hc.kernel 1 (by rw [hz,Matrix.mul_one]; ext; simp [Channel.left])
    exact hn (by rwa [Matrix.mul_one] at he)
  have hg : (Q.pair (P.pair U)).Allows S (retain E R) := (order P Q U).move hv
  obtain ⟨c,hm',hM⟩ := H.positive _ _ hg (positive_retain h hp) hl
  have hq : (Q.pair (P.pair U)).Allows S (c • retain E R) := by
    exact OpenCone.smul hg c
  obtain ⟨M,he,e,he'⟩ := certified k H hM hq
    (by rw [left_smul]; exact scale_support hc hm')
    (fun j => scale_compatible (compatible h k.1.sectors hp hs j) c)
  exact ⟨M,c,hm',he,e,he'⟩

end Center

end Holant.Pauli

