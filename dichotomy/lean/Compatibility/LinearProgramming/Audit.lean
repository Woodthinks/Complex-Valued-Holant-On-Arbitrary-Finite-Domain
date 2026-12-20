import Compatibility.LinearProgramming.Full
import Lean.Util.CollectAxioms

/-! Check the unconditional theorem against the two computational conclusions,
including hardness for a single fixed gadget and its covers. -/
set_option autoImplicit false

namespace Holant
open Holant.Directed Oracle Encoding

example (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D) :
    (Passes F → InFP input (target (F := F))) ∧
    (¬ Passes F → Hard input (target (F := F)) ∧
      ∃ G : Gadget F, ¬ PassesBase G.eval ∧
        Hard (fun c => input (G.expand c)) (fun c => target (G.expand c))) :=
  full_dichotomy D F

example (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D) :
    (Many.MatchedOnCovers F → InFP input (target (F := F))) ∧
    (¬ Many.MatchedOnCovers F → Hard input (target (F := F)) ∧
      ∃ G : Instance F, Hard (Many.onSheets G) (Many.answers G)) := by
  refine ⟨(matched_dichotomy F).1, fun h => ?_⟩
  obtain ⟨hard, ⟨G, covers, _⟩, _⟩ := (matched_dichotomy F).2 h
  exact ⟨hard, G, covers⟩

example (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D) :
    (Many.ConnectedMatched F → InFP input (target (F := F))) ∧
    (¬ Many.ConnectedMatched F → Hard input (target (F := F)) ∧
      ∃ H : Instance F, Many.Connected H ∧ 0 < H.edges ∧
        Hard (Many.onSheets H) (Many.answers H)) := by
  refine ⟨(connected_dichotomy F).1,fun h => ?_⟩
  obtain ⟨hard,_,_,_,H,_,hc,he,restricted,_⟩ := (connected_dichotomy F).2 h
  exact ⟨hard,H,hc,he,restricted⟩


open Oracle.Modular Oracle.Modular.UniformResidue Channel.Filtration in
example (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (k : ℕ) :
    ∃ (N : ℕ) (A : Machine false) (P : Bound),
    ∀ {K : Type} [Field K] {q p : ℕ} [CharP K p] (a : K ≃ Fin q), p.Prime → N < p →
    ∀ {F : Alphabet D} (G : Instance F) (b : ∀ v, F.degree (G.graph.label v) ≤ k)
      (t : Physical.Input K D (ports G)), 0 < G.vertices → Admissible G p t →
      A.Within blank (encode a (reshape G b) (inputsEquiv G b K t)) []
        (unary (a (∑ x : Fin G.edges → D, ∏ v, t v (G.graph.port x Empty.elim v))).val)
        (P.eval (G.vertices + q)) :=
  uniform_residue_evaluation D k


open Oracle.Recognition in
example {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D) :
    ∃ (n : ℕ) (g : Fin n → Gadget F) (r : Input F → Option (Fin n)),
      InFP Input.word (fun a => report (r a)) ∧
      ∀ a, (r a = none ↔ Directed.Passes a.language) ∧
        (r a = none → Easy a.language) ∧
        ∀ i, r a = some i → ¬Directed.Passes a.language ∧ Difficult a.language ∧
          ¬ Directed.PassesBase (a.gadget (g i)).eval ∧ HardRestriction (a.gadget (g i)) :=
  recognition_dichotomy F

open Structure BinaryFactors in
example {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D) :
    (∃! rc, InCell F rc) ∧
    (∀ rc, InCell F rc → rc.2 ≠ .Q → InFP input (target (F := F))) ∧
    ((Passes F ∧ ConnectedTest F ∧ InFP input (target (F := F))) ∨
      (¬ Passes F ∧ ¬ ConnectedTest F ∧ InColumn F .Q ∧ Hard input (target (F := F)) ∧
        ∃ (G : Gadget F) (H : Instance F), ¬ PassesBase G.eval ∧
          Indecomposable (ordered G.eval) ∧ HardRestriction G ∧
          (∀ U : Gadget F, ¬PassesBase U.eval → G.vertices ≤ U.vertices) ∧
          Many.Connected H ∧ 0 < H.edges ∧ Many.CoverHard H ∧
          (∀ V : Instance F, ¬Oracle.Recognition.Successful V → H.vertices ≤ V.vertices) ∧
          H.vertices ≤ G.vertices)) := by
  obtain ⟨cells, easy, branches⟩ := structural_dichotomy F
  refine ⟨cells,easy,branches.imp id ?_⟩
  rintro ⟨hp,ht,hq,d,G,H,⟨b,i,r,m⟩,⟨⟨hc,he⟩,_,hard,least⟩,le⟩
  exact ⟨hp,ht,hq,d,G,H,b,i,r,m,hc,he,hard,least,le⟩

example : FullDichotomy :=
  structural_iff_full.mp (fun _ _ _ _ F => structural_dichotomy F)

end Holant

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`Holant.full_dichotomy, `Holant.finite_domain_dichotomy,
             `Holant.matched_dichotomy, `Holant.uniform_terminal_evaluation,
             `Holant.evaluation_dichotomy, `Holant.terminal_evaluation, `Holant.Compatibility.solver,
             `Holant.uniform_residue_evaluation, `Holant.Oracle.Modular.UniformResidue.full_of_uniform,
             `Holant.hard_alternative, `Holant.connected_dichotomy,
             `Holant.structural_dichotomy, `Holant.classification_machine, `Holant.structural_iff_full,
             `Holant.Structure.cell_partition, `Holant.BinaryFactors.P_iff,
             `Holant.BinaryFactors.failure_indecomposable, `Holant.Oracle.Recognition.column_inFP,
             `Holant.Oracle.Recognition.decisionCode_injective, `Holant.Many.connected_integer_equations,
             `Holant.Many.directed_iff_connected_complex, `Holant.Many.finite_connected_tests_complex,
             `Holant.Directed.bouquet_homogeneous_integer_equations,
             `Holant.recognition_dichotomy, `Holant.Oracle.Recognition.input_exists,
             `Holant.Directed.bouquet_integer_equations, `Holant.Directed.format_integer_equations,
             `Holant.finite_format_dichotomy, `Holant.Many.directed_iff_connected,
             `Holant.Many.connected_obstruction, `Holant.Many.finite_connected_tests] do
    unless (← getEnv).contains n do throwError "Missing declaration {n}"
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unapproved dependency of {n} on {ax}"
    logInfo m!"{n} depends on {axioms}"

#print axioms Holant.full_dichotomy

#print axioms Holant.matched_dichotomy

#print axioms Holant.connected_dichotomy
#print axioms Holant.finite_format_dichotomy
#print axioms Holant.uniform_residue_evaluation
#print axioms Holant.recognition_dichotomy
#print axioms Holant.classification_machine
#print axioms Holant.structural_dichotomy
