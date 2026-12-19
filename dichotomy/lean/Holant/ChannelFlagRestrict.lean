import Holant.ChannelFlagCoordinate

/-!
# Restriction of endomorphism filtrations

Any ambient operator restricting to a slice has a restriction of at
most the original degree. The frame on the slice is independent of
that operator.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}


theorem conj_var (g h : (Matrix X X K)ˣ) (M : Matrix X X K) :
    conj (g*h) M = conj g (conj h M) := by simp [conj,mul_assoc]

theorem conj_pull {a b : X → ℝ} {L : (Matrix X X K)ˣ} (hL : Triangular.Iso a b L)
    {M : Matrix X X K} {r : ℝ} (h : Bound b b r (conj L M)) : Bound a a r M := by
  have he : L.inv * conj L M * L.val = M := by
    rw [conj,← mul_assoc L.inv,← mul_assoc L.inv,
      L.inv_val,one_mul,mul_assoc,L.inv_val,mul_one]
  rw [← he]
  exact (Bound.after hL.2 h).before hL.1

theorem conj_inc (e : Y ↪ X) {A : (Matrix X X K)ˣ} (ha : Triangular.Iso (cutoff e) (cutoff e) A)
    {M : Matrix X X K} {N : Matrix Y Y K} (hm : M * inc K e = inc K e * N) :
    (inc K e)ᵀ * conj A M * inc K e = conj (part e ha) N := by
  change _ = ((inc K e)ᵀ * A.val * inc K e) * N * corner e A.inv
  rw [conj,Matrix.mul_assoc,Matrix.mul_assoc _ A.inv,act_inc e ha.2,
      ← Matrix.mul_assoc _ (inc K e) _,Matrix.mul_assoc _ M,hm]
  simp only [Matrix.mul_assoc]

def Restricts (w : X → ℝ) (g : (Matrix X X K)ˣ) (e : Y ↪ X) (v : Y → ℝ)
    (q : (Matrix Y Y K)ˣ) :=
  ∀ (M : Matrix X X K) (N : Matrix Y Y K), M * inc K e = inc K e * N →
    ∀ r, Bound w w r (conj g M) → Bound v v r (conj q N)

theorem restrict (w : X → ℝ) (g : (Matrix X X K)ˣ) (e : Y ↪ X) :
    ∃ v q, Restricts w g e v q := by
  obtain ⟨a,L,R,h,hl,hr⟩ := Triangular.bruhat (cutoff e) w g
  refine ⟨a ∘ e,part e hr,fun M N hm r hb => ?_⟩
  rw [h,conj_var] at hb
  rw [← conj_inc e hr hm]
  exact (Bound.after (inc_back e a) (conj_pull hl hb)).before (inc_down e a)


end Controlled
end Holant.Channel.Filtration