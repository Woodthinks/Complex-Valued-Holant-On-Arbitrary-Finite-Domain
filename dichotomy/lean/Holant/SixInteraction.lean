import Holant.SixAlignedLeg
import Holant.SixProduct

/-! The mixed marginal of two purifications with aligned frames
satisfies the polarized ordinary identity. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]


namespace Triangle

variable (T W : Triangle X Y Z a b c)

def loadA (i : Fin n) (s : Fin (a i)) := T.p.coeff i * (T.A i).coeff s

def loadB (B : ∀ i, Op (Fin (b i))) (i : Fin n) : Op (Fin (b i)) :=
  Matrix.of fun u d => (T.B i).coeff u * (W.B i).coeff d * B i d u

def loadC (C : ∀ i, Op (Fin (c i))) (i : Fin n) : Op (Fin (c i)) :=
  Matrix.of fun v f => (T.C i).coeff v * (W.C i).coeff f * C i f v

set_option maxHeartbeats 900000 in
theorem interaction {B : ∀ i, Op (Fin (b i))} {C : ∀ i, Op (Fin (c i))}
    (h : Rectangular (W.zf.valᴴ * T.zf.val)) (hf : Factored (W.zf.valᴴ * T.zf.val) B C) :
    T.ket * W.ketᴴ = ∑ i, together
      (family T.L W.L T.loadA W.loadA (T.loadB W B) i)
      (family T.R W.R (fun _ _ => 1) (fun _ _ => 1) (T.loadC W C) i) := by
  rw [mixed_columns]
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [block_product h hf,Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [together,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    family,link_entry,Blocks.slice,Blocks.kraus,Matrix.of_apply,Blocks.A,xy,
    arm,star_sum,sum_mul,mul_sum]
  refine Eq.trans (commute_six (I := Fin (a i)) (J := Fin (b i)) (K := Fin (c i))
    (fun d f r w t s => T.p.coeff i * (T.B i).coeff r * (T.C i).coeff w * (T.A i).coeff s *
      T.L.vec ⟨i,s,r⟩ x * T.R.vec ⟨i,s,w⟩ y * (B i d r * C i f w) *
      star (W.p.coeff i * (W.B i).coeff d * (W.C i).coeff f * (W.A i).coeff t *
        W.L.vec ⟨i,t,d⟩ u * W.R.vec ⟨i,t,f⟩ v))) ?_
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  simp only [component,arm,loadA,loadB,loadC,Matrix.of_apply,star_mul,
    Amplitudes.coeff_star]
  ring

end Triangle

theorem Aligned.test {T W : Triangle X Y Z a b c} (h : Aligned T W) :
    Passes (T.ket * W.ketᴴ) := by
  obtain ⟨B,C,hf⟩ := factors h.2.2
  rw [T.interaction W h.2.2 hf]
  exact together_laws h _ _ _ _ _ _

end Holant.Six
