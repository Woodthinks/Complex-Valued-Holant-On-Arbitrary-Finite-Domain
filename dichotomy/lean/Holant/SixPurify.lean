import Holant.SixTriangle
import Holant.SixMatched
import Holant.ChannelDefect

/-! Normalizing a nonzero diagram determines a finite-order shape
and an isometric purification on its third leg. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]


theorem norm_factor {M : Matrix X Y ℂ} (hm : M ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ trace ((s • M) * (s • M)ᴴ) = 1 := by
  let R := M * Mᴴ
  have hp : R.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have ht : 0 < trace R := lt_of_le_of_ne hp.trace_nonneg
    (Ne.symm (mt hp.trace_eq_zero_iff.mp (mt Matrix.self_mul_conjTranspose_eq_zero.mp hm)))
  let a : ℂ := (Real.sqrt (trace R).re : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Complex.pos_iff.mp ht).1).ne')
  refine ⟨a,ha,?_⟩
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,smul_eq_mul,show star a = a by simp [a]]
  change a * a * trace R = 1
  rw [← sq,show a = (Real.sqrt (trace R).re : ℂ)⁻¹ from rfl,inv_pow,
    Corners.sqrt_nonneg_sq ht.le,inv_mul_cancel₀ ht.ne']

open Cook.Directed
variable {C D : Type} {P : Placement C D X} {Q : Placement C D Y}
    {G : Op (X × Y)} {R : Rules C D}

theorem Rules.purification (h : R.tests) (hp : R.powers) (hs : R.scales)
    (hg : G ∈ R.atPort (P.pair Q)) (hz : G ≠ 0) :
    ∃ (s : ℂ) (_ : s ≠ 0) (m : ℕ) (u v w : Fin m → ℕ)
      (T : Triangle X Y (X × Y) u v w), s • G = T.ket := by
  obtain ⟨s,hs',ht⟩ := norm_factor hz
  have hx := hs hg s
  obtain ⟨M,hm⟩ := Rules.matched h hp (R.mul hx (R.adj hx))
    (Matrix.posSemidef_self_mul_conjTranspose _) ht
  obtain ⟨T,he⟩ := Triangle.purify M hm.symm
  exact ⟨s,hs',M.n,M.a,M.b,M.c,T,he⟩

end Holant.Six
