import Holant.RecognitionInput
import Holant.Coordinates

/-! A common number field may change with the input. Its complex
embedding and the proof that the entries have the stated coordinates
are mathematical witnesses. Only the integer tables are read. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Recognition

variable {ι : Type} {n : ℕ}

def decode (b : Fin n → ℂ) (v : Fin n → ℤ) : ℂ :=
  ∑ j, (v j : ℂ) * b j

def product (t : Tables ι) (u v : Fin t.n → ℤ) : Fin t.n → ℤ :=
  fun k => ∑ i, ∑ j, u i * v j * t.prod i j k

structure Presents (t : Tables ι) (b : Fin t.n → ℂ) (x : ι → ℂ) : Prop where
  independent : LinearIndependent ℚ b
  denom_ne : t.denom ≠ 0
  unit : decode b t.unit = (t.denom : ℂ)
  prod : ∀ i j, decode b (t.prod i j) = (t.denom : ℂ) * (b i * b j)
  coord : ∀ i, decode b (t.coord i) = (t.denom : ℂ) * x i

end Holant.Oracle.Recognition
