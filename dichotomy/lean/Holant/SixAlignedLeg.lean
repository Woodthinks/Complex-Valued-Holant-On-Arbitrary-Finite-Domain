import Holant.SixLink
import Holant.SixPolarSum
import Holant.SixEnvelope

/-! The overlap condition on one leg decouples different labels and
identifies the common matrix governing each block. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]


def component (F : Frame X (Arms a b)) (i : Fin n) (x : Fin (a i)) :
    Matrix X (Fin (b i)) ℂ := Matrix.of fun p y => F.vec (arm i x y) p

def family (F G : Frame X (Arms a b)) (p q : ∀ i, Fin (a i) → ℂ)
    (N : ∀ i, Op (Fin (b i))) (i : Fin n) :=
  link (component F i) (component G i) (p i) (q i) (N i)

theorem family_laws {F G : Frame X (Arms a b)}
    (h : Rectangular (G.columnsMatrixᴴ * F.columnsMatrix))
    (p q : ∀ i, Fin (a i) → ℂ) (N : ∀ i, Op (Fin (b i))) :
    DisjointLegs (family F G p q N) ∧ ∀ i, ProductLaw (family F G p q N i) := by
  constructor
  · intro i j hij x y
    apply link_zero
    intro u v
    ext s t
    exact h.1 i j hij u s v t
  intro i
  obtain ⟨U,V,he⟩ := h.2 i
  apply link_law (A := U) (B := V)
  intro u v
  ext s t
  exact he u s v t

theorem together_laws {T W : Triangle X Y Z a b c} (h : Aligned T W)
    (p q u v : ∀ i, Fin (a i) → ℂ)
    (N : ∀ i, Op (Fin (b i))) (M : ∀ i, Op (Fin (c i))) :
    Passes (∑ i, together (family T.L W.L p q N i) (family T.R W.R u v M i)) := by
  obtain ⟨h₁,h₂⟩ := family_laws (F := T.L) (G := W.L) h.1 p q N
  obtain ⟨h₃,h₄⟩ := family_laws (F := T.R) (G := W.R) h.2.1 u v M
  exact polar_sum h₁ h₃ h₂ h₄

end Holant.Six
