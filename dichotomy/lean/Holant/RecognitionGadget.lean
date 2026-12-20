import Holant.RecognitionMinimum
import Holant.RecognitionLocus
import Holant.BinaryColumns

/-! A fixed-format selection of a smallest failing four-port diagram.
The returned diagram has the original signature labels and is already
an indecomposable witness for column Q. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Recognition
open _root_.Holant.Directed BinaryFactors MvPolynomial
open scoped Classical

variable {D : Type} (F : Alphabet D)

private abbrev GadgetCode (n : ℕ) :=
  (v : Fin (n+1)) × (lab : Fin v.val → F.Label) ×
  (m : Fin ((∑ i, F.degree (lab i)) + 1)) ×
    ((Σ i, Fin (F.degree (lab i))) ≃ (Fin m.val × Bool) ⊕ Port)

private def decodeGadget (n : ℕ) (c : GadgetCode F n) : Gadget F :=
  ⟨c.1.val,c.2.2.1.val,c.2.1,c.2.2.2⟩

theorem bounded_gadgets (n : ℕ) : {g : Gadget F | g.vertices ≤ n}.Finite := by
  have : Finite (GadgetCode F n) := by unfold GadgetCode; infer_instance
  refine (Set.finite_range (decodeGadget F n)).subset ?_
  intro G hv
  have he : G.edges ≤ ∑ i, F.degree (G.graph.label i) := by
    rw [G.graph.handshake,Fintype.card_fin]
    omega
  exact ⟨⟨⟨_,Nat.lt_succ_of_le hv⟩,G.graph.label,⟨_,Nat.lt_succ_of_le he⟩,G.graph.pin⟩,rfl⟩

variable [Fintype D] [DecidableEq D] [Nonempty D] {F}

def LeastGadget (g : Gadget F) : Prop :=
  ¬ PassesBase g.eval ∧ Structure.Indecomposable (ordered g.eval) ∧
    HardRestriction g ∧ ∀ t : Gadget F, ¬ PassesBase t.eval → g.vertices ≤ t.vertices

theorem test_gadget (g : Gadget F) :
    Tests Input.word (fun a : Input F => PassesBase (a.gadget g).eval) := by
  obtain ⟨L,hL⟩ := bouquet_integer_equations D
  apply Locus.test
  refine ⟨L,fun f => pull_test F g f.val,fun a => ?_⟩
  dsimp only
  rw [a.eval,hL]
  have eq (p : L) : eval₂Hom (algebraMap ℤ ℂ) a.val (pull_test F g p.val) =
      eval₂ (algebraMap ℤ ℂ) (formatGadgetValue F g a.val) p.val :=
    pull_test_eval F g p.val a.val
  simpa only [eq] using (show
    (∀ p ∈ L, eval₂ (algebraMap ℤ ℂ) (formatGadgetValue F g a.val) p = 0) ↔
    ∀ p : L, eval₂ (algebraMap ℤ ℂ) (formatGadgetValue F g a.val) p.val = 0 from
    ⟨fun e i => e _ i.property,fun e f hf => e ⟨f,hf⟩⟩)

variable (F)

theorem select_gadget :
    ∃ (n : ℕ) (g : Fin n → Gadget F) (r : Input F → Option (Fin n)), Tests Input.word r ∧
      ∀ a, (r a = none ↔ Passes a.language) ∧ ∀ i, r a = some i → LeastGadget (a.gadget (g i)) := by
  obtain ⟨S,hS⟩ := finite_gadget_tests F
  have enough (a : Input F) (e : ∀ g ∈ S, PassesBase (a.gadget g).eval) :
      Passes a.language := by
    apply a.pass.mpr
    refine (hS a.val).mp fun g hg => ?_
    rw [← a.eval]
    exact e g hg
  obtain ⟨n,g,r,known,_,h⟩ := search_smallest (enc := Input.word)
    (fun _ : Gadget F => True) Diagram.vertices
    (fun a : Input F => fun g => PassesBase (a.gadget g).eval) (fun a => Passes a.language)
    (fun b => (bounded_gadgets F b).subset fun _ hb => hb.1) test_gadget
    (fun a p g _ => p (a.gadget g)) S (fun _ _ => trivial) enough
  refine ⟨n,g,r,known,fun a => ⟨(h a).1,?_⟩⟩
  intro i hi
  obtain ⟨bad,least⟩ := (h a).2 i hi
  refine ⟨bad,failure_indecomposable bad,hard_on_covers _ bad,?_⟩
  intro H fail
  obtain ⟨u,rfl⟩ := Many.refill_surjective F a.val a.correct.algebraic H
  exact least u trivial fail

end Holant.Oracle.Recognition
