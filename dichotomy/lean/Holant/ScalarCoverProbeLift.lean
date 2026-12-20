import Holant.ScalarCoverPanelIdentity

/-! A measured column supplies an operator up to a scalar. A reciprocal
integral representative of its adjoint is retained as well. Lifts of
consecutive columns multiply in the original slot order. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Oracle.Chart.Transfer JointFrame Quadratic Descent Channel Channel.Filtration Pauli
open scoped Classical

variable {K L D : Type} [Field K] [Field L] [Fintype D] [DecidableEq D]
  {ν : Place L} {φ : K →+* L} {a : ChartFrame D D L}


def ProbeLift (ν : Place L) (φ : K →+* L) (a : ChartFrame D D L)
    (A : Channel.Op D) (X : Matrix D D K) : Prop :=
  ∃ (U V : Matrix D D ν.A) (c : ℂˣ) (t : Lˣ),
    U.map ν.A.subtype = (c : ℂ) • Controlled.conj a.source.g A ∧
    V.map ν.A.subtype = c.inv • Controlled.conj a.source.g Aᴴ ∧
    X.map φ = (t : L) • a.numeric.push (U.map ν.reduce)

namespace ProbeLift

variable {A B : Channel.Op D} {X Y : Matrix D D K}

theorem one : ProbeLift ν φ a 1 1 := by
  refine ⟨1,1,1,1,?_,?_,?_⟩ <;> simp [Controlled.conj,BasisMap.push,a.numeric.uv]

theorem mul (h : ProbeLift ν φ a A X) (k : ProbeLift ν φ a B Y) :
    ProbeLift ν φ a (A * B) (X * Y) := by
  obtain ⟨U,V,c,t,top,dual,low⟩ := h
  obtain ⟨S,T,b,r,left,right,read⟩ := k
  refine ⟨U*S,T*V,c*b,t*r,?_,?_,?_⟩
  · rw [Matrix.map_mul,top,left,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Controlled.conj_mul]
    rfl
  · rw [Matrix.map_mul,right,dual,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.conjTranspose_mul,Controlled.conj_mul]
    rfl
  · rw [Matrix.map_mul,low,read,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.map_mul,BasisMap.push_mul]
    rfl

theorem list_prod {I : Type} {F : I → Channel.Op D} {T : I → Matrix D D K}
    (h : ∀ i,ProbeLift ν φ a (F i) (T i)) (s : List I) :
    ProbeLift ν φ a (s.map F).prod (s.map T).prod := by
  induction s with
  | nil => exact one
  | cons i s ih => exact (h i).mul ih

end ProbeLift

def probeColumn (R : Matrix (D × D) (D × D) K) (z : D × D) : Matrix D D K :=
  Matrix.of fun i j => R (i,j) z

omit [Fintype D] [DecidableEq D] in
theorem probeColumn_map (R : Matrix (D × D) (D × D) K) (z : D × D) (φ : K →+* L) :
    (probeColumn R z).map φ = probeColumn (R.map φ) z := rfl

omit [Fintype D] [DecidableEq D] in
theorem probeColumn_paired (A B : Matrix D D K) (z : D × D) (u : K) :
    probeColumn (u • pairedOuter A B) z = (u * B z.1 z.2) • A := by
  ext i j
  simp only [probeColumn,Matrix.of_apply,Matrix.smul_apply,pairedOuter,
    Matrix.vecMulVec_apply,flat,smul_eq_mul]
  ac_rfl

end Holant.Oracle.Chart.Weyl
