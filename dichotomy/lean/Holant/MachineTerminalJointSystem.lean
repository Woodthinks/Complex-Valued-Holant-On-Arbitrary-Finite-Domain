import Holant.MachineTerminalCanonicalSlots
import Holant.MachineOptions

/-! A joint chart is a bounded polynomial system in a reciprocal frame.
One extension degree works for all terminal slot shapes and all instances. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical Kronecker

variable (D A I : Type)

abbrev PairIndex (D : Type) := (D × D) × (D × D)
abbrev Coefficient := (D × D) ⊕ (I × PairIndex D) ⊕ (I × PairIndex A)
abbrev Unknown := (D × A) ⊕ (A × D)
abbrev Equation := (D × D) ⊕ (A × A) ⊕ (I × PairIndex D)

section Ring

variable {D A I} {R : Type} [CommRing R]

def coefficients (P : Matrix D D R) (Q : I → Matrix (D × D) (D × D) R)
    (C : I → Matrix (A × A) (A × A) R) : Coefficient D A I → R
  | .inl (i,j) => P i j
  | .inr (.inl (t,i,j)) => Q t i j
  | .inr (.inr (t,i,j)) => C t i j

def entries (U : Matrix D A R) (V : Matrix A D R) : Unknown D A → R
  | .inl (i,j) => U i j
  | .inr (i,j) => V i j

def leftMatrix (v : Unknown D A → R) : Matrix D A R := fun i j => v (.inl (i,j))
def rightMatrix (v : Unknown D A → R) : Matrix A D R := fun i j => v (.inr (i,j))

variable [Fintype D] [Fintype A] [DecidableEq A]

private def equations (a : Coefficient D A I → R) (u : Unknown D A → R) : Equation D A I → R
  | .inl (i,j) => (leftMatrix u * rightMatrix u) i j - a (.inl (i,j))
  | .inr (.inl (i,j)) => (rightMatrix u * leftMatrix u) i j - (1 : Matrix A A R) i j
  | .inr (.inr (t,i,j)) =>
      ((leftMatrix u ⊗ₖ (rightMatrix u)ᵀ) * Matrix.of (fun b c => a (.inr (.inr (t,b,c)))) *
        (rightMatrix u ⊗ₖ (leftMatrix u)ᵀ)) i j - a (.inr (.inl (t,i,j)))

def system (D A I : Type) [Fintype D] [Fintype A] [DecidableEq A] :
    System (Coefficient D A I) (Unknown D A) (Equation D A I) where
  run := equations
  map f a u j := by
    rcases j with (⟨i,j⟩|⟨i,j⟩|⟨t,i,j⟩)
    · simp [equations,leftMatrix,rightMatrix,Matrix.mul_apply,Function.comp_apply,map_sum,map_mul]
    · by_cases h : i = j <;>
        simp [equations,leftMatrix,rightMatrix,Matrix.mul_apply,Matrix.one_apply,h,
          Function.comp_apply,map_sum,map_mul]
    · simp [equations,leftMatrix,rightMatrix,Matrix.mul_apply,Matrix.transpose_apply,
        Function.comp_apply,map_sum,map_mul]

omit [Fintype D] [Fintype A] [DecidableEq A] in
theorem coefficients_map {S : Type} [CommRing S] (f : R →+* S) (P : Matrix D D R)
    (Q : I → Matrix (D × D) (D × D) R) (C : I → Matrix (A × A) (A × A) R) :
    f ∘ coefficients P Q C = coefficients (P.map f) (fun i => (Q i).map f) (fun i => (C i).map f) := by
  funext j
  rcases j with (⟨i,j⟩|⟨t,i,j⟩|⟨t,i,j⟩) <;> rfl

end Ring

variable {D A I} [Fintype D] [Fintype A] [DecidableEq A]
  {K : Type} [Field K] {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {C : I → Matrix (A × A) (A × A) K} {U : Matrix D A K} {V : Matrix A D K}

theorem holds_iff (w : Unknown D A → K) :
    (system D A I).Holds (coefficients P Q C) w ↔ Fits P Q C (leftMatrix w) (rightMatrix w) := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => sub_eq_zero.mp (h (.inl (i,j))),
      Matrix.ext fun i j => sub_eq_zero.mp (h (.inr (.inl (i,j)))),fun t => Matrix.ext fun i j => ?_⟩
    exact (sub_eq_zero.mp (h (.inr (.inr (t,i,j))))).symm
  · intro h z
    rcases z with (⟨i,j⟩|⟨i,j⟩|⟨t,i,j⟩)
    · exact sub_eq_zero.mpr (congrFun (congrFun h.project i) j)
    · exact sub_eq_zero.mpr (congrFun (congrFun h.inverse i) j)
    · exact sub_eq_zero.mpr (congrFun (congrFun (h.slots t).symm i) j)

theorem Fits.holds (h : Fits P Q C U V) : (system D A I).Holds (coefficients P Q C) (entries U V) :=
  (holds_iff _).mpr h

section Shapes

variable {X : Type} (J Ω : X → Type) [∀ x,Field (J x)] [∀ x,Fintype (J x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (J x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

abbrev Shape (I : Type) (d : ℕ) := I → Fin (d + 1)
abbrev ShapeLetter (s : Shape I d) (i : I) := Fin (max 1 (s i).val)
abbrev ShapeWord (s : Shape I d) := Word (ShapeLetter s)

def shapeSlot {R : Type} [Field R] (s : Shape I d) (i : I) :
    Matrix (ShapeWord s × ShapeWord s) (ShapeWord s × ShapeWord s) R :=
  if (s i).val = 0 then 0 else canonicalSlot i

def shapeSystem (s : Shape I d) := system D (ShapeWord s) I

abbrev SufficientShapes (D : Type) [Fintype D] (J Ω : X → Type)
    [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Field (Ω x)] [∀ x,Algebra (J x) (Ω x)]
    (I : Type) [Fintype I] [DecidableEq I] (d n : ℕ) :=
  ∀ s : Shape I d,(shapeSystem (D := D) s).Sufficient J Ω n

theorem shape_degree : ∃ n : ℕ,0 < n ∧ SufficientShapes D J Ω I d n := by
  choose n pos bound using fun s : Shape I d => (shapeSystem (D := D) s).degree J Ω
  refine ⟨∏ s,n s,Finset.prod_pos (fun s _ => pos s),?_⟩
  intro s x a h L _ _ _ hd
  exact bound s x a h L (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)) hd)

end Shapes
end Holant.Oracle.Chart.JointFrame
