import Holant.Integral

/-! The fixed alphabet for a degree bound has one label of each
arity. Its zero entries leave the actual local tables free to be
supplied separately. The equality label is retained. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformResidue

def shape (D : Type) (k : ℕ) : Alphabet D where
  count := k + 1
  arity i := i.val
  entry _ _ := 0
  algebraic _ _ := isAlgebraic_zero

theorem degree_le (D : Type) (k : ℕ) (i : (shape D k).Label) :
    (shape D k).degree i ≤ max k 2 := by
  cases i with
  | none => exact le_max_right _ _
  | some i => exact (Nat.le_of_lt_succ i.isLt).trans (le_max_left _ _)

def model (D : Type) [DecidableEq D] (k : ℕ) : Integral.Model (shape D k) where
  α := 0
  integral := isIntegral_zero
  denom := 1
  denom_ne := one_ne_zero
  table
    | none, x => if x (0 : Fin 2) = x (1 : Fin 2) then 1 else 0
    | some _, _ => 0
  scale := by
    intro i x
    cases i with
    | none =>
      change Integral.specialize 0 (if x (0 : Fin 2) = x (1 : Fin 2) then 1 else 0) =
        ((1 : ℤ) : ℂ) * (if x (0 : Fin 2) = x (1 : Fin 2) then 1 else 0)
      split <;> simp
    | some i =>
      change Integral.specialize 0 0 = ((1 : ℤ) : ℂ) * 0
      simp

theorem model_poly (D : Type) [DecidableEq D] (k : ℕ) :
    (model D k).poly = Polynomial.X := by
  change minpoly ℤ (0 : ℂ) = Polynomial.X
  have inj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (0 : ℤ) inj

def special (D : Type) [DecidableEq D] (k : ℕ) (K : Type) [Field K] :
    AdjoinRoot (model D k).poly →+* K :=
  AdjoinRoot.lift (algebraMap ℤ K) 0 (by simp [model_poly])

theorem special_root (D : Type) [DecidableEq D] (k : ℕ) (K : Type) [Field K] :
    special D k K (AdjoinRoot.root (model D k).poly) = 0 :=
  AdjoinRoot.lift_root _

end Holant.Oracle.Modular.UniformResidue
