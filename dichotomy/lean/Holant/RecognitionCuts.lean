import Holant.RecognitionMinors

/-! The two four-port questions are finite systems of integer equations
after negation. The bound is uniform in the numerical entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Recognition
open Structure MvPolynomial BinaryFactors _root_.Holant.Directed
open scoped Classical

variable {D : Type} {F : Alphabet D}

private def portOrder (G : Diagram F (Fin 4)) : Gadget F where
  vertices := G.vertices
  edges := G.edges
  graph := {
    label := G.graph.label
    pin := G.graph.pin.trans (Equiv.sumCongr (Equiv.refl _) order) }

variable [Fintype D] [DecidableEq D]

private theorem portOrder_eval (G : Diagram F (Fin 4)) :
    ordered (portOrder G).eval = G.eval := by
  funext x
  unfold ordered Diagram.eval Wiring.eval Wiring.term
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (G.graph.label v))
  funext i
  dsimp only [portOrder,Wiring.port,Equiv.trans_apply,Equiv.sumCongr_apply]
  cases G.graph.pin ⟨v,i⟩ <;> simp

private theorem no_Q (F : Alphabet D) :
    (∀ g : Gadget F, ¬Indecomposable (ordered g.eval)) ↔ ¬HasQ F := by
  constructor
  · rintro h ⟨G,hG⟩
    exact h (portOrder G) ((portOrder_eval G).symm ▸ hG)
  · exact fun h g e => h ⟨numbered g,by rw [numbered_eval]; exact e⟩

private theorem no_four (F : Alphabet D) :
    (∀ g : Gadget F, Pairing (ordered g.eval)) ↔ ¬Structure.Witness F 4 := by
  constructor
  · rintro h ⟨_,_,G,_,np⟩
    exact np (by rw [← portOrder_eval G]; exact h _)
  · intro h g
    by_contra np
    have nz : ordered g.eval ≠ 0 := by
      intro e
      refine np ((pairing_four_iff _).mpr ⟨{0,1},by decide,?_⟩)
      rw [e,splits_iff_minors]
      exact fun _ _ => rfl
    exact h ⟨le_rfl,⟨2,rfl⟩,numbered g,by rw [numbered_eval]; exact nz,
      by rw [numbered_eval]; exact np⟩

theorem gadget_polynomial (g : Gadget F) :
    PolynomialTensor (Input.val (F := F)) (fun a => ordered (a.gadget g).eval) := by
  refine ⟨fun u => pull_test F g (X (u ∘ order.symm)),fun u a => ?_⟩
  dsimp only [ordered]
  rw [a.eval]
  change eval₂ (algebraMap ℤ ℂ) a.val (pull_test F g (X (u ∘ order.symm))) = _
  rw [pull_test_eval,eval₂_X]

theorem locus_off_Q (F : Alphabet D) :
    Locus Input.val (fun a : Input F => ¬HasQ a.language) := by
  let R := fun a : Input F => fun g => ¬Indecomposable (ordered (a.gadget g).eval)
  apply (Locus.all (R := R) fun g => (gadget_polynomial g).decomposable).congr
  intro a
  rw [← no_Q]
  refine ⟨fun h g => ?_,fun h g => h (a.gadget g)⟩
  obtain ⟨u,rfl⟩ := Many.refill_surjective F a.val a.correct.algebraic g
  exact h u

theorem locus_no_four (F : Alphabet D) :
    Locus Input.val (fun a : Input F => ¬Structure.Witness a.language 4) := by
  let R := fun a : Input F => fun g => Pairing (ordered (a.gadget g).eval)
  apply (Locus.all (R := R) fun g => (gadget_polynomial g).pairing ⟨2,rfl⟩).congr
  intro a
  rw [← no_four]
  refine ⟨fun h g => ?_,fun h g => h (a.gadget g)⟩
  obtain ⟨u,rfl⟩ := Many.refill_surjective F a.val a.correct.algebraic g
  exact h u

end Holant.Oracle.Recognition
