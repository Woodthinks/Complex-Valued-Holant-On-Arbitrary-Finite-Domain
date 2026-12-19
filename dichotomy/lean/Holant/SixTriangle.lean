import Holant.SixSlice
import Holant.SixSchmidt
import Holant.SixColours

/-! Three matched pairs sharing one classical label. The dimensions are
explicit indices so two purifications of the same shape can be compared. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


variable [Fintype X] [Fintype Y] [Fintype Z]

structure Triangle (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (a b c : Fin n → ℕ) where
  p : Amplitudes (Fin n)
  A : ∀ i, Amplitudes (Fin (a i))
  B : ∀ i, Amplitudes (Fin (b i))
  C : ∀ i, Amplitudes (Fin (c i))
  L : Frame X (Arms a b)
  R : Frame Y (Arms a c)
  U : Frame Z (Arms b c)

namespace Triangle

variable (T : Triangle X Y Z a b c)

abbrev xy : Blocks X Y :=
  ⟨n,a,b,c,T.p,T.A,T.B,T.C,T.L,T.R⟩

abbrev yx : Blocks Y X :=
  ⟨n,a,c,b,T.p,T.A,T.C,T.B,T.R,T.L⟩

def flip (x : Arms a b) : Arms b a := ⟨x.1,x.2.2,x.2.1⟩

def turn (F : Frame X (Arms a b)) : Frame X (Arms b a) where
  vec i := F.vec (flip i)
  orth i j := by
    have he : Function.Injective (flip (a := b) (b := a)) :=
      Function.LeftInverse.injective (g := flip) (fun _ => rfl)
    simp only [F.orth,he.eq_iff]

abbrev zx : Blocks Z X :=
  ⟨n,b,c,a,T.p,T.B,T.C,T.A,T.U,turn T.L⟩

def ket : Matrix (X × Y) Z ℂ := T.xy.slice * T.U.columnsMatrixᵀ

theorem ket_gram : T.ket * T.ketᴴ = T.xy.rho := by
  have he : T.U.columnsMatrixᵀ * T.U.columnsMatrixᵀᴴ = 1 := by
    rw [show T.U.columnsMatrixᵀᴴ = T.U.columnsMatrixᴴᵀ by ext; simp,
      ← Matrix.transpose_mul,T.U.isometry,Matrix.transpose_one]
  rw [ket,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ T.U.columnsMatrixᵀ,he,Matrix.mul_one,T.xy.slice_gram]

theorem purify (M : Blocks X Y) {G : Matrix (X × Y) Z ℂ}
    (hg : G * Gᴴ = M.rho) : ∃ T : Triangle X Y Z M.a M.b M.c, G = T.ket := by
  obtain ⟨F,hf⟩ := schmidt M.sample_slice (hg.trans M.slice_gram.symm)
  exact ⟨⟨M.p,M.eta,M.beta,M.theta,M.L,M.R,F⟩,hf⟩

def xf : Columns X (Arms a b) := ⟨T.L.columnsMatrix,T.L.isometry⟩
def yf : Columns Y (Arms a c) := ⟨T.R.columnsMatrix,T.R.isometry⟩
def zf : Columns Z (Arms b c) := ⟨T.U.columnsMatrix,T.U.isometry⟩

end Triangle
end Holant.Six
