import Holant.RecognitionArithmetic
import Holant.RecognitionRead
import Mathlib.Algebra.MvPolynomial.Eval

/-! Evaluating fixed integer equations on a variable multiplication
table. We carry a nonzero common denominator through additions and
products, so a final zero test uses only the integer numerator vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Oracle.Recognition
open MvPolynomial

variable {ι X : Type} {enc : X → Word} {t : X → Tables ι}
  {b : ∀ x, Fin (t x).n → ℂ} {z : X → ι → ℂ}

private def Available (enc : X → Word) (t : X → Tables ι)
    (b : ∀ x, Fin (t x).n → ℂ) (f : X → ℂ) : Prop :=
  ∃ (d : X → ℤ) (u : ∀ x, Fin (t x).n → ℤ),
    Signed false (fun _ => True) enc d ∧
    ReadVec enc (n := fun x => (t x).n) u ∧
    ∀ x, d x ≠ 0 ∧ decode (b x) (u x) = (d x : ℂ) * f x

private theorem decode_scale {n : ℕ} (l : Fin n → ℂ) (a : ℤ) (u : Fin n → ℤ) :
    decode l (fun i => a * u i) = (a : ℂ) * decode l u := by
  simp only [decode,Finset.mul_sum,Int.cast_mul,mul_assoc]

private theorem decode_add {n : ℕ} (l : Fin n → ℂ) (u v : Fin n → ℤ) :
    decode l (fun i => u i + v i) = decode l u + decode l v := by
  simp only [decode,Int.cast_add,add_mul,Finset.sum_add_distrib]

private theorem Available.add {f g : X → ℂ} (h : Available enc t b f) (k : Available enc t b g) :
    Available enc t b (fun x => f x + g x) := by
  obtain ⟨d,u,hd,hu,hf⟩ := h
  obtain ⟨e,v,he,hv,hg⟩ := k
  refine ⟨fun x => d x * e x,fun x i => e x * u x i + d x * v x i,hd.mul he,?_,?_⟩
  · intro Y code a i ha hi
    exact ((he.read a ha).mul (hu a i ha hi)).add ((hd.read a ha).mul (hv a i ha hi))
  intro x
  refine ⟨mul_ne_zero (hf x).1 (hg x).1,?_⟩
  rw [decode_add,decode_scale,decode_scale,(hf x).2,(hg x).2,Int.cast_mul]
  ring

variable (access : Access enc t) (present : ∀ x, Presents (t x) (b x) (z x))

include access present

private theorem Available.mul {f g : X → ℂ} (h : Available enc t b f) (k : Available enc t b g) :
    Available enc t b (fun x => f x * g x) := by
  obtain ⟨d,u,hd,hu,hf⟩ := h
  obtain ⟨e,v,he,hv,hg⟩ := k
  refine ⟨fun x => (t x).denom * (d x * e x),fun x => product (t x) (u x) (v x),
    access.denom.mul (hd.mul he),access.mul hu hv,fun x =>
    ⟨mul_ne_zero (present x).denom_ne (mul_ne_zero (hf x).1 (hg x).1),?_⟩⟩
  rw [(present x).decode_product,(hf x).2,(hg x).2,Int.cast_mul,Int.cast_mul]
  ring

private theorem available_eval (p : MvPolynomial ι ℤ) :
    Available enc t b (fun x => eval₂ (algebraMap ℤ ℂ) (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_,fun x i => a * (t x).unit i,access.denom,?_,fun x => ⟨(present x).denom_ne,?_⟩⟩
    · intro Y code r i hr hi
      exact (Signed.const _ a).mul (access.unit r i hr hi)
    dsimp only
    rw [decode_scale,(present x).unit,eval₂_C,eq_intCast,mul_comm]
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    exact Available.mul access present hp
      ⟨_,_,access.denom,access.coord i,fun x => ⟨(present x).denom_ne,(present x).coord i⟩⟩

theorem test_equation (p : MvPolynomial ι ℤ) :
    Tests enc (fun x => eval₂ (algebraMap ℤ ℂ) (z x) p = 0) := by
  obtain ⟨d,u,_,hu,h⟩ := available_eval access present p
  refine (access.test_zero hu).iff fun x => ?_
  rw [← (present x).zero_iff,(h x).2,mul_eq_zero,
    or_iff_right (Int.cast_ne_zero.mpr (h x).1)]

end Holant.Oracle.Recognition
