import Holant.ResidueIntrinsicLaws

/-! Chart choices multiply by a single nonzero scalar on each tensor
word. This holds also when the word revisits the same local label. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}


namespace IntrinsicRow
variable {h : Ready f} (E : ∀ i,Entry ν (C i) (h.Free i))

open Observation Bundle Quadratic.Follows
variable {s : Finset I} {j : I} {A : ∀ i,EndAt D K i}
    (R : Coefficients ν f C)

variable (c : h.Circuit j s)

def rep (b : ∀ i,(E i).Tag) (i : I) := (E i).U (b i)

def face (b : ∀ i,(E i).Tag) (i : I) := (rep E b i).map ν.reduce

theorem live_word (b : ∀ i,(E i).Tag) :
    Weyl.kron (face E b) *ᵥ R.x ≠ 0 := by
  let N := fun i => ((E i).V (b i)).map ν.reduce
  have inv : Weyl.kron N * Weyl.kron (face E b) = 1 := by
    have left (i : I) : N i * face E b i = 1 := by
      rw [face,rep,show N i = _ from rfl,← Matrix.map_mul,(E i).inverse,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Weyl.kron_mul,funext left,Weyl.kron_one]
  intro z
  have zero := congrArg (fun w => Weyl.kron N *ᵥ w) z
  rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,Matrix.mulVec_zero] at zero
  have mass := R.normalized
  rw [zero,dotProduct_zero] at mass
  exact zero_ne_one mass

def onSet (b : ∀ t : s,(E t).Tag) (i : I) : (E i).Tag :=
  if hi : i ∈ s then b ⟨i,hi⟩ else 0

def packet (t : s) := (E t).basis (c.unpaired t.property)

theorem lift_set (b : ∀ t : s,(E t).Tag) :
    ∃ r : I → ℂ,(∀ i,r i ≠ 0) ∧
      Coefficients.acts ν C (rep E (onSet E b)) (fun i => r i • placed (packet E c) b i) := by
  have each (i : I) : ∃ t : ℂ,t ≠ 0 ∧
      (rep E (onSet E b) i).map ν.A.subtype * C i = C i * (t • placed (packet E c) b i) := by
    by_cases hi : i ∈ s
    · obtain ⟨t,nz,e,_⟩ := (E i).lead (c.unpaired hi) (b ⟨i,hi⟩)
      refine ⟨t,nz,?_⟩
      rw [placed,rep,onSet,dite_eq_left hi,dite_eq_left hi]
      exact e
    refine ⟨1,one_ne_zero,?_⟩
    rw [placed,rep,onSet,dite_eq_right hi,dite_eq_right hi,(E i).unit,one_smul,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]
  choose r nz e using each
  exact ⟨r,nz,e⟩

theorem lift_one (a : (E j).Tag) {N : Op (D j)}
    (eq : ((E j).U a).map ν.A.subtype * C j = C j * N) :
    Coefficients.acts ν C (rep E (Function.update (fun _ => 0) j a)) (isolated N) := by
  intro i
  by_cases hi : i = j
  · subst i
    rw [rep,isolated,Function.update_self,Function.update_self]
    exact eq
  rw [rep,isolated,Function.update_of_ne hi,Function.update_of_ne hi,(E i).unit,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]

theorem face_one (a : (E j).Tag) :
    face E (Function.update (fun _ => 0) j a) = single j ((alphabet E).U j a) := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [face,rep,Function.update_self,single_here]
    rfl
  rw [face,rep,Function.update_of_ne hi,(E i).unit,single_else _ hi,
    Matrix.map_one _ (map_zero _) (map_one _)]

end IntrinsicRow

end Holant.Pauli.Change
