import Holant.RecognitionMinimum
import Holant.RecognitionLocus
import Holant.ConnectedEquations

/-! A least failing connected base can be selected by the decision
machine itself. Its minimality also holds against disconnected bases,
by the size-preserving connected-component theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Recognition
open Many _root_.Holant.Directed
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

def Input.base (a : Input F) (G : Instance F) : Instance a.language :=
  refill F a.val a.correct.algebraic G

def Successful (G : Instance F) : Prop :=
  ∀ R : Representative G, R.val ≠ 0 → R.Matched

def Eligible (G : Instance F) : Prop := Connected G ∧ 0 < G.edges

def LeastConnected (G : Instance F) : Prop :=
  Eligible G ∧ ¬ Successful G ∧ CoverHard G ∧
    ∀ H : Instance F, ¬Successful H → G.vertices ≤ H.vertices

theorem test_base (G : Instance F) :
    Tests Input.word (fun a : Input F => Successful (a.base G)) := by
  obtain ⟨L,hL⟩ := connected_integer_equations_refill G
  apply Locus.test
  refine ⟨L,Subtype.val,fun a => ?_⟩
  exact (hL a.val a.correct.algebraic).trans
    ⟨fun e i => e _ i.property,fun e f hf => e ⟨f,hf⟩⟩

omit [Nonempty D] [Fintype D] [DecidableEq D] in
private theorem base_eligible (a : Input F) (G : Instance F) :
    Eligible (a.base G) ↔ Eligible G :=
  and_congr (refill_connected F a.val a.correct.algebraic G) Iff.rfl

private theorem least_all {G : Instance F} (h : Eligible G) (hf : ¬Successful G)
    (least : ∀ H : Instance F, Eligible H → ¬Successful H → G.vertices ≤ H.vertices) :
    LeastConnected G := by
  have hard : CoverHard G := by
    obtain ⟨R,bad⟩ := not_forall.mp hf
    exact R.hard_on_failure (fun hm => bad (fun _ => hm))
  refine ⟨h,hf,hard,fun H bad => ?_⟩
  by_contra lt
  apply bad
  apply matched_up_to H.vertices _ H le_rfl
  intro K hk hc he
  by_contra fail
  exact lt ((least K ⟨hc,he⟩ fail).trans hk)

variable (F)

theorem select_connected :
    ∃ (n : ℕ) (g : Fin n → Instance F) (r : Input F → Option (Fin n)), Tests Input.word r ∧
      (∀ i, Eligible (g i)) ∧ ∀ a, (r a = none ↔ Passes a.language) ∧
        ∀ i, r a = some i → LeastConnected (a.base (g i)) := by
  obtain ⟨S,elig,hS⟩ := finite_connected_tests F
  obtain ⟨n,g,r,known,he,h⟩ :=
    search_smallest (enc := Input.word) Eligible Diagram.vertices
      (fun a : Input F => fun G => Successful (a.base G)) (fun a => Passes a.language)
      (finite_connected F) test_base
      (fun a p G _ => directed_iff_matched.mp p (a.base G))
      S elig (fun a => (hS a.val a.correct.algebraic).mpr)
  refine ⟨n,g,r,known,he,fun a => ⟨(h a).1,?_⟩⟩
  intro i hi
  obtain ⟨bad,least⟩ := (h a).2 i hi
  refine least_all ((base_eligible a _).mpr (he i)) bad ?_
  intro H hH fail
  obtain ⟨u,rfl⟩ := refill_surjective F a.val a.correct.algebraic H
  exact least u ((base_eligible a u).mp hH) fail

end Holant.Oracle.Recognition
