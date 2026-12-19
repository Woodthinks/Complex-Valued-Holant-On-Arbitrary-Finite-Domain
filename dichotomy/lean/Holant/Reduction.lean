import Holant.Dichotomy
import Holant.Bounds
import Holant.Size
import Holant.Noetherian
import Holant.Stationarity
import Holant.Detection

/-! Mathematical outputs of the two reductions, before the two missing
polynomial-time constructions. All constants are for one alphabet. -/

set_option autoImplicit false
noncomputable section
namespace Holant
open Holant.Directed Integral Reconstruction Residues Encoding Oracle

namespace FieldEvaluation
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

def residues (G : Instance F) (p : ℕ) : (model F).Residue p :=
  fieldResidues (model F) G (Bounds.bad (model F)) (sieve_squarefree (model F) _) p

theorem residues_correct (G : Instance F) (p : ℕ) (hp : p ∈ Bounds.sieve (model F) G) :
    residues G p = (model F).residue G p :=
  fieldResidues_correct _ _ _ _ _ hp

def conversion (F : Alphabet D) : (model F).Index → Fin (Coordinates.dim F) → ℚ :=
  Classical.choose (model F).rational_conversion

/-- Rational coordinates synthesized from modular contractions. The
vertex-free diagram uses the coordinates of the unit element. -/
def vector (G : Instance F) : Fin (Coordinates.dim F) → ℚ :=
  if G.vertices = 0 then (Coordinates.basis F).equivFun 1
  else (((model F).denom ^ G.vertices : ℤ) : ℚ)⁻¹ •
    ∑ i, centered (Bounds.sieve (model F) G).toList (goodPrimes_coprime _ _)
      ((model F).bound G) ((model F).coefficient (residues G) i) • conversion F i

theorem vector_correct (G : Instance F) : vector G = Coordinates.output G := by
  unfold vector
  split
  · unfold Coordinates.output
    apply congrArg
    apply Subtype.ext
    exact (empty_partition G ‹_›).symm
  · exact Classical.choose_spec (model F).rational_conversion G
      (Nat.pos_of_ne_zero ‹_›) _ (Int.natAbs_ne_zero.mpr (exceptional_ne (model F)))
      (residues G) (residues_correct G)

theorem word_correct (G : Instance F) : answer (vector G) = target G :=
  congrArg _ (vector_correct G)

/-- Every factor field has polynomially bounded size in the bit encoding. -/
theorem cardinality (G : Instance F) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ Bounds.sieve (model F) G) (q : Factor (K := ZMod p) (reduced (model F) p)) :
    Nat.card (AdjoinRoot q.val) ≤
      Bounds.slope (model F) ^ (2 * (model F).poly.natDegree) *
        ((input G).length + 1) ^ (2 * (model F).poly.natDegree) :=
  (Bounds.field_polynomial _ _ hp q).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le G)) _))

theorem count_bound (G : Instance F) :
    (∑ p : ↥(Bounds.sieve (model F) G), Bounds.factorCount (model F) G p) ≤
    Bounds.slope (model F) ^ 2 * (model F).poly.natDegree * ((input G).length + 1)^2 :=
  (Bounds.field_count_quadratic (model F) G).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le G)) _))

/-- A supplied bit program only has to implement the field formula. The
other proofs about the modular algorithm are independent of the program. -/
def implementation (M : Machine false) (p : Bound)
    (run : ∀ G : Instance F, M.Within blank (input G) [] (answer (vector G))
      (p.eval (input G).length)) : ProofData.ModularAlgorithm F where
  excluded _ := Bounds.bad (model F)
  positive _ := Int.natAbs_ne_zero.mpr (exceptional_ne (model F))
  residues := residues
  correct G _ := residues_correct G
  coordinates := vector
  conversion G := by
    rw [vector_correct, Coordinates.decode_output]
    split
    · exact empty_partition G ‹_›
    · exact (exact_from_fields (model F) G (Nat.pos_of_ne_zero ‹_›)).symm
  program := M
  time := p
  run := run

end FieldEvaluation

/-- There is one list per state type for the inner identities. The outer
ordinary gadget and balanced tensor still depend on the alphabet. -/
theorem structural_alternatives (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset (TestIndex D), ∀ F : Alphabet D,
      (Passes F ∧ ∀ G : Gadget F,
        (∀ c : Cover, 0 < c.n → partition (G.expand c) = 0) ∨
        ∃ U : Four D, U ∈ closure (Gauge.orbit G.eval) ∧ Balanced U ∧ U ≠ 0 ∧
          Detection.LinearTest U ∧ ∀ c : Cover, partition (G.expand c) = c.value U) ∨
      (¬Passes F ∧ ∃ (G : Gadget F) (U : Four D),
        U ∈ closure (Gauge.orbit G.eval) ∧ Balanced U ∧ U ≠ 0 ∧
        (∃ e ∈ s, ¬ e.Checks U) ∧
        ∀ c : Cover, ProofData.encodeValue F (c.value U) = target (G.expand c)) := by
  obtain ⟨s, hs⟩ := failure_finite D
  refine ⟨s, fun F => ?_⟩
  by_cases h : Passes F
  · left
    refine ⟨h, fun G => ?_⟩
    simpa only [Detection.ordinary_iff] using (Gauge.alternatives h G)
  · obtain ⟨G,U,hu,hb,hn,he⟩ := (hs F).mp h
    exact .inr ⟨h,G,U,hu,hb,hn,he,ProofData.orbit_target G U hu⟩

end Holant
