import Holant.FiniteProduct
import Holant.Integral
import Holant.Bouquet

/-! The computational statement for the directed bouquet test.

`FullDichotomy` is the general goal. `HardAlternative.lean` proves the hard
branch and reduces the goal to the tractable branch. `MachineOneState.lean`
proves `DichotomyFor` for arbitrary algebraic weights on a one-element domain. -/

set_option autoImplicit false
noncomputable section
namespace Holant
open Holant.Directed Oracle Encoding

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

def Easy (F : Alphabet D) : Prop := InFP input (target (F := F))

def Difficult (F : Alphabet D) : Prop := Hard input (target (F := F))

/-- A restriction uses the same incidence encoding as its parent problem.
This formulation does not need a machine to renumber an arbitrary cover. -/
def onCover (G : Gadget F) (c : Cover) : Word := input (G.expand c)

def HardRestriction (G : Gadget F) : Prop :=
  Hard (onCover G) (fun c => target (G.expand c))

theorem restriction_hard {G : Gadget F} (h : HardRestriction G) : Difficult F :=
  h.enlarge (valid F) (fun c => ⟨G.expand c, rfl, rfl⟩)

def DichotomyFor (F : Alphabet D) : Prop :=
  (Passes F → Easy F) ∧
  (¬ Passes F → Difficult F ∧ ∃ G : Gadget F, ¬PassesBase G.eval ∧ HardRestriction G)

/-- Main formal target. The variables range over finite nonempty state sets.
The criterion is the ordinary directed version of the four-port test. -/
def FullDichotomy : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D), DichotomyFor F

theorem alternatives (h : DichotomyFor F) :
    (Passes F ∧ Easy F) ∨ (¬Passes F ∧ Difficult F) := by
  by_cases e : Passes F
  · exact .inl ⟨e, h.1 e⟩
  · exact .inr ⟨e, (h.2 e).1⟩

namespace ProofData
open Integral Reconstruction

/-- Implementation obligation on the algorithmic side. The polynomial is
uniform in the graph. Answers at primes outside the sieve are immaterial. -/
structure ModularAlgorithm (F : Alphabet D) where
  excluded : Instance F → ℕ
  positive : ∀ G, excluded G ≠ 0
  residues : Instance F → ∀ p, (model F).Residue p
  correct : ∀ G, 0 < G.vertices →
    ∀ p ∈ goodPrimes ((model F).bits G (excluded G)) (excluded G),
      residues G p = (model F).residue G p
  coordinates : Instance F → Fin (Coordinates.dim F) → ℚ
  conversion : ∀ G, Coordinates.decode F (coordinates G) =
    if G.vertices = 0 then 1 else (model F).answer G (excluded G) (residues G)
  program : Machine false
  time : Bound
  run : ∀ G, program.Within blank (input G) [] (answer (coordinates G)) (time.eval (input G).length)

theorem ModularAlgorithm.output (A : ModularAlgorithm F) (G : Instance F) :
    A.coordinates G = Coordinates.output G := by
  apply (Coordinates.decode_eq_iff G _).mp
  rw [A.conversion]
  split
  · exact (empty_partition G ‹_›).symm
  · have hn := Nat.pos_of_ne_zero ‹G.vertices ≠ 0›
    exact (model F).answer_correct G hn _ (A.positive G) _ (A.correct G hn)

theorem ModularAlgorithm.easy (A : ModularAlgorithm F) : Easy F := by
  refine ⟨A.program, A.time, fun G => ?_⟩
  rw [target, ← A.output]
  exact A.run G

/-- Evaluation in the number field of F. The extension by the empty word is
never used on orbit-closure values as proved by 'orbit_target'. -/
def encodeValue (F : Alphabet D) (z : ℂ) : Word := by
  classical
  exact if h : ∃ x, Coordinates.decode F x = z then answer (Classical.choose h) else []

theorem encodeValue_partition (G : Instance F) :
    encodeValue F (partition G) = target G := by
  have h : ∃ x, Coordinates.decode F x = partition G :=
    ⟨_, Coordinates.decode_output G⟩
  unfold encodeValue
  rw [dite_eq_left h, (Coordinates.decode_eq_iff G _).mp (Classical.choose_spec h)]
  rfl

theorem orbit_target (G : Gadget F) (U : Four D)
    (hu : U ∈ closure (Gauge.orbit G.eval)) (c : Cover) :
    encodeValue F (c.value U) = target (G.expand c) := by
  rw [← cover_eval G hu, encodeValue_partition]

/-- Remaining local hardness problem. Each verifier must be simulated
uniformly on all its input words, using values of this one balanced tensor. -/
def ReductionsAt (G : Gadget F) (U : Four D) : Prop :=
  ∀ v : Verifier, Reduces (fun x => (count v x).bits)
    (onCover G) (fun c => encodeValue F (c.value U))

theorem to_restriction (G : Gadget F) (U : Four D)
    (hu : U ∈ closure (Gauge.orbit G.eval)) (r : ReductionsAt G U) :
    HardRestriction G := by
  obtain ⟨A,hA⟩ := valid F
  refine ⟨⟨A, fun c => hA (G.expand c)⟩, ?_⟩
  rintro f ⟨v,hv⟩
  rw [funext hv]
  have e := funext (orbit_target G U hu)
  exact e ▸ r v

def LocalHardness (F : Alphabet D) : Prop :=
  ∀ (G : Gadget F) (U : Four D), U ∈ closure (Gauge.orbit G.eval) →
    Balanced U → U ≠ 0 → ¬ Ordinary U → ReductionsAt G U

theorem hard_of_failure (h : LocalHardness F) (hf : ¬ Passes F) :
    Difficult F ∧ ∃ G : Gadget F, ¬PassesBase G.eval ∧ HardRestriction G := by
  obtain ⟨G,U,hu,hb,hn,ho⟩ := (failure_iff F).mp hf
  have r := to_restriction G U hu (h G U hu hb hn ho)
  exact ⟨restriction_hard r, G, fun e => ho (e U hu hb hn), r⟩

end ProofData

/-- Conditional assembly. The type explicitly displays both requirements. -/
theorem assemble (algorithm : Passes F → Nonempty (ProofData.ModularAlgorithm F))
    (hard : ProofData.LocalHardness F) : DichotomyFor F := by
  constructor
  · intro hp
    obtain ⟨A⟩ := algorithm hp
    exact A.easy
  · exact ProofData.hard_of_failure hard

/-- This family is proved without a computational promise or reduction input. -/
theorem one_state_phases [Unique D] {k : ℕ} (hk : 0 < k)
    (h : ∀ (i : Fin F.count) (x : Fin (F.arity i) → D),
      F.entry i x = 0 ∨ F.entry i x ^ k = 1) : DichotomyFor F :=
  ⟨fun _ => FiniteProduct.phase_inFP F hk h, fun e => (e (FiniteProduct.passes F)).elim⟩

theorem bouquet_hard_of_local (h : ProofData.LocalHardness Bouquet.language) :
    Difficult Bouquet.language :=
  (ProofData.hard_of_failure h Bouquet.language_fails).1

end Holant
