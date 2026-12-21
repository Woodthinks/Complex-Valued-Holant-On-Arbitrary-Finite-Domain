import Compatibility.LinearProgramming.Full
import Framework.ClassificationExamples
import Lean.Util.CollectAxioms

/-! Optional end-to-end consequences. The full companion supplies its
machine and hardness proofs. The ordinary Framework build has no
dependency on the LP library. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace Holant.Framework.Companion
open Structure

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (F : Alphabet A)

theorem classified :
    (∃! u : ((Row × Column) × Option ℕ), ClassifiedAt F u.1 u.2) ∧
    (∀ r s b, ClassifiedAt F (r,s) b → s ≠ .Q → Easy F) ∧
    ((Directed.Passes F ∧ Easy F) ∨
      (¬Directed.Passes F ∧ InColumn F .Q ∧ First F (some 4) ∧
        Difficult F ∧ MinimalObstructions F)) := by
  obtain ⟨_,easy,h⟩ := structural_dichotomy F
  refine ⟨partition F,fun r s _ c => easy (r,s) c.1,?_⟩
  rcases h with ⟨p,_,e⟩ | ⟨p,_,q,d,m⟩
  · exact Or.inl ⟨p,e⟩
  exact Or.inr ⟨p,q,(four_iff F).mpr (witness_four_of_Q F q),d,m⟩

/-- The program recognizes the column and the complexity branch at
fixed format. The refinement by the row is a separate assertion. -/
theorem recognition : Oracle.Recognition.Classified F := classification_machine F

theorem one_label (D : Type) [Fintype D] [DecidableEq D] [Nontrivial D] :
    ∃ F G : Alphabet D, F.count=1 ∧ G.count=1 ∧
      (∀ i, F.arity i=4) ∧ (∀ i, G.arity i=4) ∧
      Signs.Table F={scalarOrbit 0,scalarOrbit 1} ∧ Signs.Table F=Signs.Table G ∧
      ClassifiedAt F (.F0,.Q) (some 4) ∧ ClassifiedAt G (.F0,.Q) (some 4) ∧
      Directed.Passes F ∧ ¬Directed.Passes G ∧ Easy F ∧ Difficult G :=
  Applications.one_label full_dichotomy D

theorem prescribed {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (A : Paths.Menu D)
    (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L] :
    ∃ F G : Alphabet (D × L),
      Paths.binary F=(Paths.directions A.words).map (Paths.Menu.amp L) ∧
      Paths.binary F=Paths.binary G ∧
      InColumn F .Q ∧ InColumn G .Q ∧ First F (some 4) ∧ First G (some 4) ∧
      Directed.Passes F ∧ ¬Directed.Passes G ∧ Easy F ∧ Difficult G :=
  Applications.prescribed full_dichotomy A L

theorem prescribed_arity (D : Type) [Fintype D] [DecidableEq D] (k : 3 ≤ Fintype.card D)
    {n : ℕ} (s : 4≤n) (e : Even n) :
    ∃ F G : Alphabet D, Late.Pair F G n ∧ Late.Closed F ∧ Late.Closed G ∧
      InColumn F .P ∧ Easy F ∧ Easy G :=
  Applications.prescribed_arity full_dichotomy D k s e

open Examples
theorem all_sixteen (r : Row) :
    (∀ s, ClassifiedAt (lang r (menu s)) (r,s) (level s) ∧ Easy (lang r (menu s))) ∧
    (ClassifiedAt (lang r .hard) (r,.Q) (some 4) ∧ Difficult (lang r .hard)) ∧
    (∀ s, binaryTable (lang r (menu s))=binaryTable (lang r .hard)) :=
  all_cells (fun _ _ => finite_domain_dichotomy _) r

theorem same_table_opposite_tests (r : Row) :
    (Easy (lang r .copy) ∧ Directed.Passes (lang r .copy)) ∧
    (Difficult (lang r .hard) ∧ ¬Directed.Passes (lang r .hard)) ∧
    binaryTable (lang r .copy)=binaryTable (lang r .hard) :=
  ⟨⟨((all_sixteen r).1 .Q).2,copy_pass _⟩,⟨(all_sixteen r).2.1.2,failure _⟩,same_table _ _ _⟩

end Holant.Framework.Companion

open Lean in
run_cmd do
  for n in #[`Holant.Framework.Companion.classified, `Holant.Framework.Companion.recognition,
             `Holant.Framework.Companion.one_label,
             `Holant.Framework.Companion.prescribed,
             `Holant.Framework.Companion.prescribed_arity,
             `Holant.Framework.Companion.all_sixteen,
             `Holant.Framework.Companion.same_table_opposite_tests] do
    unless (← getEnv).contains n do throwError "Missing {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved dependency of {n} on {ax}"
    logInfo m!"{n} depends on {axs}"
