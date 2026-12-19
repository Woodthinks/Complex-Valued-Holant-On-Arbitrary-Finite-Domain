import Holant.ClassicalWeyl
import Holant.QuadraticSpecialization

/-!
# From the line-mass test to the local chart

A translated test on the original projective labels is transported through
the recovered unitary coordinates. Normalization phases disappear from
the squared expectation. In particular the positive test required by the
residue argument can be stated before any choice of character coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix Quadratic ClassicalSum
open scoped MatrixOrder ComplexOrder

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [AddCommGroup G]

namespace Projective

def mass (T : Projective X G) (v : X → ℂ) (g : G) :=
  Complex.normSq (star v ⬝ᵥ T.U g *ᵥ v)

def ExpectationTest (T : Projective X G) (v : X → ℂ) :=
  Tested (fun g h => T.mass v (g+h))

namespace Weyl

variable {T : Projective X G} {M : Planes T.chars} (W : T.Weyl M)

theorem physical (v : X → ℂ) (a : M.T) (b : M.L) :
    Complex.normSq (star v ⬝ᵥ W.line a b *ᵥ v) = T.mass v (a.val+b.val) := by
  obtain ⟨c,_,he⟩ := W.representative a b
  have hu := W.unitary a b
  rw [he,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,T.unit] at hu
  have hc : star c * c = 1 :=
    smul_left_injective ℂ (show (1 : Op X) ≠ 0 from one_ne_zero) (hu.trans (one_smul _ _).symm)
  have hn : Complex.normSq c = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,Complex.ofReal_one,mul_comm]
    exact hc
  rw [he,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.normSq_mul,hn,one_mul]
  rfl

def read (v : X → ℂ) := W.matᴴ *ᵥ v

variable [Fintype M.T]

theorem normal (v : X → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∑ x, Complex.normSq (W.read v x) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,← hv]
  have he : star (W.read v) ⬝ᵥ W.read v = star v ⬝ᵥ v := by
    rw [read,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
      W.coordinates]
  rw [← he,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Complex.mul_conj,mul_comm]
  rfl

theorem expected (v : X → ℂ) (a : M.T) (b : M.L) :
    M.chars.expectation (W.read v) (fun x => star (W.read v x)) a b =
      star v ⬝ᵥ W.line a b *ᵥ v := by
  classical
  let w := W.read v
  let B := W.matᴴ * W.line a b * W.mat
  have he : star w ⬝ᵥ B *ᵥ w = star v ⬝ᵥ W.line a b *ᵥ v := by
    unfold w B read
    rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,W.coordinates,W.coordinates]
  rw [← he]
  change (∑ x, star (w (x+a)) * M.chars.val b x * w x) = _
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x+a)]
  · simp only [show B _ _ = _ from W.entries a b (x+a) x,↓reduceIte,mul_assoc]
  · intro y _ hy
    simp only [show B _ _ = _ from W.entries a b y x,hy,↓reduceIte,zero_mul,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem mass_eq (v : X → ℂ) (p : M.T × M.L) :
    M.chars.mass (W.read v) p = T.mass v (p.1.val + p.2.val) := by
  rw [Characters.mass,W.expected,W.physical]

variable {v : X → ℂ}

theorem test (h : T.ExpectationTest v) : BlockRankOne (M.chars.mass (W.read v)) := by
  let f : M.T × M.L → G := fun p => p.1.val+p.2.val
  have hf (p q : M.T × M.L) : M.chars.mass (W.read v) (p+q) = T.mass v (f p+f q) := by
    rw [W.mass_eq]
    congr 1
    change p.1.val + q.1.val + (p.2.val + q.2.val) = p.1.val+p.2.val+(q.1.val+q.2.val)
    abel
  intro p q r hp hq t
  rw [hf] at hp hq
  simp only [hf]
  exact Tested.minors h hp hq (f t)

variable [Fintype M.L]

theorem chart (h : T.ExpectationTest v) (hv : star v ⬝ᵥ v = 1)
    {y : M.T} (hy : W.read v y ≠ 0) : Chart (W.read v) y :=
  M.chars.normalized_chart _ (W.normal v hv) (W.test h) hy

omit [Fintype M.L] in
/-- Transport a fixed integral presentation of the chart data to the
specialization theorem. -/
def model {R : Type} [CommRing R] (ι : R →+* ℂ) (hi : Function.Injective ι)
    (h : T.ExpectationTest v) (hv : star v ⬝ᵥ v = 1)
    (chi : M.L → M.T → R) (ket dual : M.T → R)
    (hc : ∀ b x, ι (chi b x) = M.chars.val b x)
    (hk : ∀ x, ι (ket x) = W.read v x) (hd : ∀ x, ι (dual x) = star (W.read v x)) :
    Model R M.T M.L where
  embed := ι
  injective := hi
  chars := M.chars
  chi := chi
  realization := hc
  ket := ket
  dual := dual
  adjoint := fun x => (hd x).trans (congrArg star (hk x)).symm
  norm := by simp only [hk]; exact W.normal v hv
  test := by simp only [hk]; exact W.test h

end Weyl
end Projective

end Holant.Pauli

