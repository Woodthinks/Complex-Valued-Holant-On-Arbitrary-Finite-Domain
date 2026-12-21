import Framework.Partition
import Framework.WeightedWitness
import Framework.TwinLanguage
import Framework.Switch

/-! Four states encoded by two binary coordinates. The first coordinate
carries the row generators. The second carries an isotropic vector or a
positive interaction, according to the chosen example. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure

abbrev D := K × K
abbrev Tag := Option (Fin 4)

inductive Kind where
  | plain
  | triple
  | copy
  | six
  | hard
  deriving DecidableEq

def growth : Row → Bool
  | .I0 | .I1 => true
  | _ => false

def pinned : Row → Bool
  | .F1 | .I1 => true
  | _ => false

def high : Kind → Bool
  | .copy | .triple | .six => true
  | _ => false

def wide : Kind → ℕ
  | .six => 6
  | _ => 4

def size (c : Kind) : Fin 4 → ℕ := ![2,2,4,wide c]

def ar (c : Kind) : Tag → ℕ
  | none => 2
  | some i => size c i

def first (r : Row) (x : Fin 2 → K) : ℕ :=
  if x 0=x 1 then if growth r && decide (x 0=0) then 2 else 1 else 0

def pin (r : Row) (x : Fin 2 → K) : ℕ :=
  if pinned r then
    if x 0=0 ∧ x 1=(if growth r then 1 else 0) then 1 else 0
  else if x 0=x 1 then 1 else 0

def equal2 (x : Fin 2 → K) : ℕ := if x 0=x 1 then 1 else 0
def pairs (x : Fin 4 → K) : ℕ := if x 0=x 1 ∧ x 2=x 3 then 1 else 0
def triple (x : Fin 4 → K) : ℕ := if x 0=0 ∧ x 1=x 2 ∧ x 2=x 3 then 1 else 0
def allEq {n : ℕ} (x : Fin n → K) : ℕ := if ∀ i j, x i=x j then 1 else 0

def upper : (c : Kind) → (Fin (wide c) → K) → ℕ
  | .plain => pairs
  | .triple => triple
  | .copy => allEq
  | .six => allEq
  | .hard => pairs

def X (r : Row) (c : Kind) : (i : Tag) → (Fin (ar c i) → K) → ℕ
  | none => equal2
  | some 0 => first r
  | some 1 => pin r
  | some 2 => pairs
  | some 3 => upper c

def U (a : K) : ℂ := if a=0 then 1 else Complex.I
def strand {n : ℕ} (x : Fin n → K) := ∏ i, U (x i)

def interact (x : Fin 4 → K) : ℂ := (pairs x:ℂ)*Bouquet.H id (x 0) (x 2)

def branch : (c : Kind) → (Fin (wide c) → K) → ℂ
  | .plain => fun x => pairs x
  | .triple => strand
  | .copy => strand
  | .six => strand
  | .hard => interact

def Y (c : Kind) : (i : Tag) → (Fin (ar c i) → K) → ℂ
  | none => fun x => equal2 x
  | some 0 => fun x => equal2 x
  | some 1 => fun x => equal2 x
  | some 2 => fun x => pairs x
  | some 3 => branch c

theorem algebraic {n : ℕ} (x : Fin n → K) : IsAlgebraic ℚ (strand x) := by
  apply IsIntegral.isAlgebraic
  apply IsIntegral.prod
  intro i _
  unfold U
  split
  · exact isAlgebraic_one.isIntegral
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact (IsAlgebraic.neg isAlgebraic_one).isIntegral

theorem values (c : Kind) (i : Tag) (x) : IsAlgebraic ℚ (Y c i x) := by
  rcases i with _|i
  · exact isAlgebraic_natCast _
  fin_cases i
  · exact isAlgebraic_natCast _
  · exact isAlgebraic_natCast _
  · exact isAlgebraic_natCast _
  cases c
  · exact isAlgebraic_natCast _
  · exact algebraic _
  · exact algebraic _
  · exact algebraic _
  · exact (isAlgebraic_natCast _).mul (isAlgebraic_natCast _)

def Xc (r : Row) (c : Kind) (i : Tag) (x : Fin (ar c i) → K) : ℂ := X r c i x
def data (r : Row) (c : Kind) := Twin.labels (Xc r c) (Y c)

def lang (r : Row) (c : Kind) : Alphabet D where
  count := 4
  arity := size c
  entry i := data r c (some i)
  algebraic i _ := (isAlgebraic_natCast _).mul (values c (some i) _)

end Holant.Framework.Examples
