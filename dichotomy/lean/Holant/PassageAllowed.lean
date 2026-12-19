import Holant.PassageTrace
import Holant.PassageJoin

/-! Implementing the normalized Choi composition in the physical spaces. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Passage
open Matrix Channel Cook.Directed Conditional
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {V : K → Matrix X Y ℂ} {W : L → Matrix Y Z ℂ}
    {C D B : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] {base : Bundle C} {S : Set (Gate base D)}
    [Fintype B] [DecidableEq B]
    {P Q T : Placement C D B}
    {U : Matrix B X ℂ} {F : Matrix B Y ℂ} {G : Matrix B Z ℂ}

def Allowed (S : Set (Gate base D)) (P Q : Placement C D B)
    (U : Matrix B X ℂ) (F : Matrix B Y ℂ) (V : K → Matrix X Y ℂ) :=
  (P.pair Q.dual).Allows S (choi (embed U F V))

theorem normalize (H : Physical S) (hv : Allowed S P Q U F V)
    (hu : Uᴴ * U = 1) (hf : Fᴴ * F = 1) (h : Supported V) :
    Allowed S P Q U F (normalized V) := by
  have hc : Compression (embed U F V) V U F := ⟨hu,hf,h,rfl⟩
  have he : P.Allows S (Channel.expand U (root (sigma V))⁻¹) := by
    rw [← hc.normalizer_eq]
    apply allows_powers _ (normalizer_hull _)
    rw [sigma,← left_choi]
    exact Placement.Allows.left hv
  have e : embed U F (normalized V) =
      embed (Channel.expand U (root (sigma V))⁻¹) (1 : Op B) (embed U F V) := by
    funext k
    simp only [embed,normalized,Channel.expand,Matrix.conjTranspose_one,
      Matrix.mul_one,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
  have hb : Q.dual.Allows S 1 := Placement.allows_one H.identity H.ports
  have ho := he.pair hb
  have h₀ := (ho.mul hv).mul (ho.adjoint H.adjoint)
  rw [Allowed,e,← expand_choi,Matrix.conjTranspose_one,Matrix.transpose_one]
  exact h₀

omit [DecidableEq X] in
theorem series (H : Physical S) (hv : Allowed S P Q U F V) (hw : Allowed S Q T F G W)
    (hf : Fᴴ * F = 1) (hg : Gᴴ * G = 1) (hs : Supported W) :
    Allowed S P T U G (Channel.Passage.join V W) := by
  have he : embed U G (Channel.Passage.join V W) =
      compose (embed U F V) (embed F G (normalized W)) := by
    funext k
    simp only [embed,Channel.Passage.join,compose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fᴴ F,hf,Matrix.one_mul]
  rw [Allowed,he]
  exact compose_allowed H hv (normalize H hw hf hg hs)

end Holant.Pauli.Passage
