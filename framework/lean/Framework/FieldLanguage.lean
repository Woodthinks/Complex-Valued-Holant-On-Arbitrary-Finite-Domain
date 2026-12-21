import Framework.FieldCube

/-! A finite algebraic alphabet with every Pauli label and the bundled
affine cube, indexed over an arbitrary finite field of characteristic two. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix Structure
open scoped ComplexConjugate
variable {D : Type} [Field D] (ψ : AddChar D ℂ)

abbrev Tag (D : Type) := Option (D × D)

def ar : Tag D → ℕ
  | none => 8
  | some _ => 2

def tagCode : (t : Tag D) → Code (Fin (ar t))
  | none => cube
  | some _ => equal

omit [Field D] in
theorem tag_dual (t : Tag D) : Dual (tagCode t) := by
  cases t
  · exact cube_dual
  · exact equal_dual

variable [DecidableEq D]

def lab : (t : Tag D) → (Fin (ar t) → D) → ℂ
  | none => block
  | some p => gate ψ p.1 p.2

theorem label_law (t : Tag D) : Law ψ (tagCode t) (lab ψ t) := by
  cases t
  · exact block_law _
  · exact gate_law _ _ _

variable [CharP D 2]

theorem signs (t : Tag D) (x) : lab ψ t x = 0 ∨ lab ψ t x = 1 ∨ lab ψ t x = -1 := by
  cases t with
  | none =>
    change block x = 0 ∨ block x = 1 ∨ block x = -1
    unfold block
    split <;> simp
  | some p =>
    have c (a : D) : ψ a = 1 ∨ ψ a = -1 := by
      apply sq_eq_one_iff.mp
      rw [sq,← ψ.map_add_eq_mul,CharTwo.add_self_eq_zero,ψ.map_zero_eq_one]
    simp only [lab,gate,Weyl.W,Matrix.of_apply]
    split
    · exact Or.inr (c _)
    · exact Or.inl rfl

variable [Fintype D]

def field : Alphabet D where
  count := Fintype.card (Tag D)
  arity j := ar ((Fintype.equivFin (Tag D)).symm j)
  entry j := lab ψ ((Fintype.equivFin (Tag D)).symm j)
  algebraic j x := by
    rcases signs ψ _ x with g|g|g
    · rw [g]; exact isAlgebraic_zero
    · rw [g]; exact isAlgebraic_one
    · rw [g]; exact IsAlgebraic.neg isAlgebraic_one

theorem field_real (i : Fin (field ψ).count) (x) :
    conj ((field ψ).entry i x)=(field ψ).entry i x := by
  change conj (lab ψ _ x)=lab ψ _ x
  rcases signs ψ _ x with g|g|g <;> rw [g] <;> simp

def locals : (i : (field ψ).Label) → Code (Fin ((field ψ).degree i))
  | none => equal
  | some i => tagCode ((Fintype.equivFin (Tag D)).symm i)

theorem locals_dual (i : (field ψ).Label) : Dual (locals ψ i) := by
  cases i
  · exact equal_dual
  · exact tag_dual _

theorem local_law (i : (field ψ).Label) : Law ψ (locals ψ i) ((field ψ).table i) := by
  cases i
  · exact wire_law ψ
  · exact label_law ψ _

end Holant.Framework.BinaryCode
