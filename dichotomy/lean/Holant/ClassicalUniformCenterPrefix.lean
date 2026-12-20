import Holant.ClassicalUniformCenterProductIdentity
import Holant.ClassicalUniformCenterProductPauli

/-! Folding the centers from one fixed prefix order preserves exactly
two possibilities on each branch: scalar identity or the complete
Pauli center. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] (T : Projective X G) (c : ℂ)

def centerState (complete : Bool) : Op (HH (X := X)) :=
  if complete then pauliSpan T else c • Channel.outer (1 : Op (H (X := X)))

theorem productRange_state (nonzero : c ≠ 0)
    (positive : (c • Channel.outer (1 : Op (H (X := X)))).PosSemidef)
    (idempotent : (c • Channel.outer (1 : Op (H (X := X)))) *
      (c • Channel.outer (1 : Op (H (X := X)))) = c • Channel.outer (1 : Op (H (X := X))))
    (a b : Bool) : productRange (centerState T c a) (centerState T c b) = centerState T c (a || b) := by
  cases a <;> cases b
  · simpa [centerState] using productRange_identity_self c nonzero positive idempotent
  · simpa [centerState,pauliSpan] using
      productRange_scalar_one_left c nonzero T.lineProjector (pauliSpan_positive T) (pauliSpan_idempotent T)
  · simpa [centerState,pauliSpan] using
      productRange_scalar_one_right c nonzero T.lineProjector (pauliSpan_positive T) (pauliSpan_idempotent T)
  · simpa [centerState] using productRange_pauli T

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {base : Bundle C} {S : Set (Gate base D)} (h : History S)

def prefixFlag (initial : h.J → Bool) (stages : List (h.J → Bool)) (j : h.J) : Bool :=
  stages.foldl (fun current flag => current || flag j) (initial j)

def branchChoice (scalar complete : h.J → Op (HH (X := X)))
    (flag : h.J → Bool) (j : h.J) : Op (HH (X := X)) :=
  if flag j then complete j else scalar j

omit [Nonempty X] in
/-- The fold accepts a different embedded scalar and Pauli center on
each history branch; it only uses their local two-state product law. -/
theorem productFold_branchChoice (scalar complete : h.J → Op (HH (X := X)))
    (law : ∀ j a b,productRange (if a then complete j else scalar j)
      (if b then complete j else scalar j) = if a || b then complete j else scalar j)
    (initial : h.J → Bool) (stages : List (h.J → Bool)) :
    productFold h (branchChoice h scalar complete initial)
      (stages.map (branchChoice h scalar complete)) =
      branchChoice h scalar complete (prefixFlag h initial stages) := by
  induction stages generalizing initial with
  | nil => rfl
  | cons flag rest ih =>
    simp only [List.map_cons,productFold]
    have eq : (fun j => productRange (branchChoice h scalar complete initial j)
        (branchChoice h scalar complete flag j)) =
        branchChoice h scalar complete (fun j => initial j || flag j) := by
      funext j
      exact law j (initial j) (flag j)
    rw [eq,ih]
    rfl

theorem productFold_state (nonzero : c ≠ 0)
    (positive : (c • Channel.outer (1 : Op (H (X := X)))).PosSemidef)
    (idempotent : (c • Channel.outer (1 : Op (H (X := X)))) *
      (c • Channel.outer (1 : Op (H (X := X)))) = c • Channel.outer (1 : Op (H (X := X))))
    (initial : h.J → Bool) (stages : List (h.J → Bool)) :
    productFold h (fun j => centerState T c (initial j))
      (stages.map (fun flag j => centerState T c (flag j))) =
      fun j => centerState T c (prefixFlag h initial stages j) := by
  induction stages generalizing initial with
  | nil => rfl
  | cons flag rest ih =>
    simp only [List.map_cons,productFold]
    have eq : (fun j => productRange (centerState T c (initial j)) (centerState T c (flag j))) =
        (fun j => centerState T c (initial j || flag j)) := by
      funext j
      exact productRange_state T c nonzero positive idempotent (initial j) (flag j)
    rw [eq,ih]
    rfl

variable [DecidableEq D] [Nonempty D] (physical : Physical S) (P : Placement C D X)

include physical in
omit [Nonempty X] in
theorem controls_prefix_branchChoices (scalar complete : h.J → Op (HH (X := X)))
    (law : ∀ j a b,productRange (if a then complete j else scalar j)
      (if b then complete j else scalar j) = if a || b then complete j else scalar j)
    (initial : h.J → Bool) (stages : List (h.J → Bool))
    (start : h.Controls (Physical.matrices (Physical.matrices P)) (branchChoice h scalar complete initial))
    (available : ∀ flag ∈ stages,h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h scalar complete flag)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h scalar complete (prefixFlag h initial stages)) := by
  have gate := History.controls_productFold physical h (Physical.matrices P)
    (branchChoice h scalar complete initial) (stages.map (branchChoice h scalar complete)) start (by
      intro B member
      obtain ⟨flag,hflag,rfl⟩ := List.mem_map.mp member
      exact available flag hflag)
  rw [productFold_branchChoice h scalar complete law initial stages] at gate
  exact gate

include physical in
/-- A fixed physical prefix list realizes the Boolean branch invariant
in one common controlled gate. -/
theorem controls_prefix_states (nonzero : c ≠ 0)
    (positive : (c • Channel.outer (1 : Op (H (X := X)))).PosSemidef)
    (idempotent : (c • Channel.outer (1 : Op (H (X := X)))) *
      (c • Channel.outer (1 : Op (H (X := X)))) = c • Channel.outer (1 : Op (H (X := X))))
    (initial : h.J → Bool) (stages : List (h.J → Bool))
    (start : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => centerState T c (initial j)))
    (available : ∀ flag ∈ stages,h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => centerState T c (flag j))) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => centerState T c (prefixFlag h initial stages j)) := by
  have gate := History.controls_productFold physical h (Physical.matrices P)
    (fun j => centerState T c (initial j))
    (stages.map (fun flag j => centerState T c (flag j))) start (by
      intro B member
      obtain ⟨flag,hflag,rfl⟩ := List.mem_map.mp member
      exact available flag hflag)
  rw [productFold_state T c h nonzero positive idempotent initial stages] at gate
  exact gate

end Holant.Pauli.UniformCenter
