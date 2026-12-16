import Holant.ChannelState

/-!
# Equivalence of primitive projections

A nonzero corner between two primitive projections is one-dimensional.
Normalizing any nonzero element gives a partial isometry. Equivalence classes
of these isometries will be the classical labels of the matched form.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

variable {R W Z : Op X}

/-- An oriented matrix unit, mapping the Q-space isometrically onto the P-space. -/
structure Leg (A : SA X) (P Q W : Op X) : Prop where
  mem : W ∈ A
  left : P * W = W
  right : W * Q = W
  target : W * Wᴴ = P
  source : Wᴴ * W = Q

theorem Leg.id (hp : Projection A P) : Leg A P P P :=
  ⟨hp.mem,hp.idem,hp.idem,by rw [hp.herm,hp.idem],by rw [hp.herm,hp.idem]⟩

theorem Leg.reverse (h : Leg A P Q W) (hp : Projection A P) (hq : Projection A Q) :
    Leg A Q P Wᴴ := by
  refine ⟨star_mem h.mem,?_,?_,?_,?_⟩
  · simpa only [Matrix.conjTranspose_mul,hq.herm] using congrArg Matrix.conjTranspose h.right
  · simpa only [Matrix.conjTranspose_mul,hp.herm] using congrArg Matrix.conjTranspose h.left
  · rw [Matrix.conjTranspose_conjTranspose,h.source]
  · rw [Matrix.conjTranspose_conjTranspose,h.target]

theorem Leg.compose (h : Leg A P Q W) (k : Leg A Q R Z) : Leg A P R (W * Z) := by
  refine ⟨A.mul_mem h.mem k.mem,?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,h.left]
  · rw [Matrix.mul_assoc,k.right]
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc W Z,
      k.target,h.right,h.target]
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Wᴴ,
      h.source,Matrix.mul_assoc,k.left,k.source]

def Linked (A : SA X) (P Q : Op X) : Prop := ∃ W, Leg A P Q W

theorem Linked.refl (hp : Projection A P) : Linked A P P := ⟨P,Leg.id hp⟩

theorem Linked.symm (h : Linked A P Q) (hp : Projection A P) (hq : Projection A Q) :
    Linked A Q P := by
  obtain ⟨W,hw⟩ := h
  exact ⟨Wᴴ,hw.reverse hp hq⟩

theorem Linked.trans (h : Linked A P Q) (k : Linked A Q R) : Linked A P R := by
  obtain ⟨W,hw⟩ := h
  obtain ⟨Z,hz⟩ := k
  exact ⟨W * Z,hw.compose hz⟩

theorem sqrt_nonneg_sq {z : ℂ} (hz : 0 ≤ z) : (Real.sqrt z.re : ℂ)^2 = z := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Complex.nonneg_iff.mp hz).1]
  exact Complex.ext rfl (Complex.nonneg_iff.mp hz).2

theorem gram_factor (hp : Atom A P) (hw : W ∈ A) (hl : P * W = W) (hn : W ≠ 0) :
    ∃ c : ℂ, 0 < c ∧ W * Wᴴ = c • P := by
  have hr : Wᴴ * P = Wᴴ := by
    simpa only [Matrix.conjTranspose_mul,hp.herm] using congrArg Matrix.conjTranspose hl
  obtain ⟨c,hc⟩ := hp.scalar (A.mul_mem hw (show Wᴴ ∈ A from star_mem hw))
  rw [← Matrix.mul_assoc,hl,Matrix.mul_assoc,hr] at hc
  refine ⟨c,?_,hc⟩
  have ht : 0 < trace (W * Wᴴ) :=
    lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose W).trace_nonneg
      (Ne.symm (mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hn))
  rw [hc,Matrix.trace_smul,smul_eq_mul] at ht
  apply lt_of_mul_lt_mul_right _ hp.positive.trace_nonneg
  rw [zero_mul]
  exact ht

theorem linked_of_nonzero (hp : Atom A P) (hq : Atom A Q) (hw : W ∈ A)
    (hl : P * W = W) (hr : W * Q = W) (hn : W ≠ 0) :
    Linked A P Q := by
  obtain ⟨c,hc,he⟩ := gram_factor hp hw hl hn
  have hr' : Q * Wᴴ = Wᴴ := by
    simpa only [Matrix.conjTranspose_mul,hq.herm] using congrArg Matrix.conjTranspose hr
  obtain ⟨d,_,hf⟩ := gram_factor hq (show Wᴴ ∈ A from star_mem hw) hr'
    (mt Matrix.conjTranspose_eq_zero.mp hn)
  rw [Matrix.conjTranspose_conjTranspose] at hf
  have hcd : (c-d) • W = 0 := by
    rw [sub_smul, sub_eq_zero]
    calc
      _ = W * Wᴴ * W := by rw [he,Matrix.smul_mul,hl]
      _ = _ := by rw [Matrix.mul_assoc,hf,Matrix.mul_smul,hr]
  have hd := sub_eq_zero.mp ((smul_eq_zero.mp hcd).resolve_right hn)
  rw [← hd] at hf
  let a : ℂ := (Real.sqrt c.re : ℂ)⁻¹
  have ha : star a = a := by simp [a]
  have hac : (a * a) * c = 1 := by
    unfold a
    rw [← sq, inv_pow, sqrt_nonneg_sq hc.le, inv_mul_cancel₀ hc.ne']
  refine ⟨a • W,A.smul_mem hw _,?_,?_,?_,?_⟩
  · rw [Matrix.mul_smul,hl]
  · rw [Matrix.smul_mul,hr]
  · rw [Matrix.conjTranspose_smul,ha,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
      hac,one_smul]
  · rw [Matrix.conjTranspose_smul,ha,Matrix.smul_mul,Matrix.mul_smul,hf,smul_smul,smul_smul,
      hac,one_smul]

theorem corner_zero (hp : Atom A P) (hq : Atom A Q) (hne : ¬Linked A P Q)
    {B : Op X} (hb : B ∈ A) : P * B * Q = 0 := by
  by_contra hz
  apply hne
  apply linked_of_nonzero hp hq (A.mul_mem (A.mul_mem hp.mem hb) hq.mem) _ _ hz
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.idem]
  · rw [Matrix.mul_assoc,hq.idem]

theorem corner_scalar (hp : Atom A P) (hw : Leg A P Q W)
    {B : Op X} (hb : B ∈ A) : ∃ c : ℂ, P * B * Q = c • W := by
  obtain ⟨c,hc⟩ := hp.scalar (A.mul_mem hb (show Wᴴ ∈ A from star_mem hw.mem))
  refine ⟨c,?_⟩
  have he := congrArg (fun Z : Op X => Z * W) hc
  simpa only [Matrix.mul_assoc,hw.left,hw.source,Matrix.smul_mul] using he

/-- The weight of a primitive projection in a faithful state. -/
def weight (D P : Op X) := trace (D * P)

theorem weight_pos (hd : D.PosDef) (hp : Atom A P) : 0 < weight D P := by
  have he : trace (Pᴴ * D * P) = trace (D * P) := by
    rw [hp.herm,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,hp.idem]
  have hn : 0 ≤ trace (D * P) :=
    (hd.posSemidef.conjTranspose_mul_mul_same P).trace_nonneg.trans_eq he
  exact lt_of_le_of_ne hn (Ne.symm (mt (trace_faithful hd hp.positive).mp hp.ne_zero))

def spectator (D Q : Op X) := (weight D Q)⁻¹ • (Q * D * Q)

theorem Leg.state (h : Leg A P Q W) (hp : Atom A P) (hq : Atom A Q)
    {E : Op X → Op X} (e : Preserves A D E) (hd : D.PosDef) :
    Wᴴ * D * W = weight D P • spectator D Q := by
  apply trace_unique
  intro B
  obtain ⟨c,hc⟩ := hq.scalar (e.image B)
  have hw : Wᴴ ∈ A := star_mem h.mem
  have hwq : Q * Wᴴ = Wᴴ := (h.reverse hp.toProjection hq.toProjection).left
  have hs : W * E B * Wᴴ = c • P := by
    calc
      _ = W * (Q * E B * Q) * Wᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.right, Matrix.mul_assoc _ Q Wᴴ, hwq]
      _ = _ := by rw [hc,Matrix.mul_smul,h.right,Matrix.smul_mul,h.target]
  rw [Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, Matrix.trace_mul_comm Wᴴ, Matrix.mul_assoc D,
    ← e.keeps_trace, e.mul_right _ hw, e.mul_left _ h.mem, hs, Matrix.mul_smul,
    Matrix.trace_smul]
  rw [spectator,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul,
    Matrix.mul_assoc Q, Matrix.mul_assoc Q, Matrix.trace_mul_comm Q, Matrix.mul_assoc D Q B,
    Matrix.mul_assoc D (Q * B) Q,
    ← e.keeps_trace (Q * B * Q), e.mul_right _ hq.mem, e.mul_left _ hq.mem, hc, Matrix.mul_smul,
    Matrix.trace_smul]
  change c * weight D P = weight D P * ((weight D Q)⁻¹ * (c * weight D Q))
  rw [mul_comm c (weight D Q), inv_mul_cancel_left₀ (weight_pos hd hq).ne', mul_comm]

theorem Leg.state_transport (h : Leg A P Q W) (hp : Atom A P) (hq : Atom A Q)
    {E : Op X → Op X} (e : Preserves A D E) (hd : D.PosDef) (hc : D * P = P * D) :
    D * W = weight D P • (W * spectator D Q) := by
  calc
    _ = W * (Wᴴ * D * W) := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.target,← hc,Matrix.mul_assoc,h.left]
    _ = _ := by rw [h.state hp hq e hd,Matrix.mul_smul]

end Corners
end Holant.Channel