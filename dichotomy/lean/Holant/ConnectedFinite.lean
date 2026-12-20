import Holant.SealCriterion

/-! A fixed list of connected incidence patterns suffices for every
algebraic table of one format. The pattern list is chosen before any
entries of the tables are supplied. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many
open _root_.Holant.Directed

variable {D : Type} (F : Alphabet D)

/-- Retain the label set and arities and refill every entry. -/
def withEntries (x : FormatCoordinates F → ℂ) (hx : ∀ z, IsAlgebraic ℚ (x z)) :
    Alphabet D where
  count := F.count
  arity := F.arity
  entry i u := x ⟨i,u⟩
  algebraic _ _ := hx _

private theorem same_degrees (x : FormatCoordinates F → ℂ) (hx : ∀ z, IsAlgebraic ℚ (x z)) :
    F.degree = (withEntries F x hx).degree := by
  funext i
  cases i <;> rfl

private def retype {I V E B : Type} {r s : I → ℕ} (eq : r = s) (g : Wiring r V E B) :
    Wiring s V E B := eq ▸ g

private theorem retype_undo {I V E B : Type} {r s : I → ℕ} (eq : r = s)
    (g : Wiring s V E B) : retype eq (retype eq.symm g) = g := by
  subst s
  rfl

private theorem retype_pin {I V E B : Type} {r s : I → ℕ} (eq : r = s)
    (g : Wiring r V E B) (u : E × Bool ⊕ B) :
    ((retype eq g).pin.symm u).1 = (g.pin.symm u).1 := by
  subst s
  rfl

def refill {B : Type} (x : FormatCoordinates F → ℂ) (hx : ∀ z, IsAlgebraic ℚ (x z))
    (G : Diagram F B) : Diagram (withEntries F x hx) B :=
  ⟨G.vertices,G.edges,retype (same_degrees F x hx) G.graph⟩

theorem refill_surjective {B : Type} (x : FormatCoordinates F → ℂ)
    (hx : ∀ z, IsAlgebraic ℚ (x z)) : Function.Surjective (refill (B := B) F x hx) := by
  rintro ⟨v,e,g⟩
  refine ⟨⟨v,e,retype (same_degrees F x hx).symm g⟩,?_⟩
  exact congrArg (Diagram.mk v e) (retype_undo _ _)

theorem refill_connected (x : FormatCoordinates F → ℂ)
    (hx : ∀ z, IsAlgebraic ℚ (x z)) (G : Instance F) :
    Connected (refill F x hx G) ↔ Connected G := by
  have e (u : Color G × Bool) :
      ((ends (refill F x hx G)).symm u).1 = ((ends G).symm u).1 :=
    retype_pin (same_degrees F x hx) G.graph (.inl u)
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨hv,fun χ hχ => h χ (fun c => ?_)⟩
    exact (congrArg χ (e (c,false))).trans ((hχ c).trans (congrArg χ (e (c,true))).symm)
  · rintro ⟨hv,h⟩
    refine ⟨hv,fun χ hχ => h χ (fun c => ?_)⟩
    exact (congrArg χ (e (c,false))).symm.trans ((hχ c).trans (congrArg χ (e (c,true))))

private abbrev Code (n : ℕ) :=
  (v : Fin (n+1)) × (lab : Fin v.val → F.Label) ×
  (m : Fin ((∑ i, F.degree (lab i)) + 1)) ×
    ((Σ i, Fin (F.degree (lab i))) ≃ (Fin m.val × Bool) ⊕ Empty)

private def readCode (n : ℕ) (c : Code F n) : Instance F :=
  ⟨c.1.val,c.2.2.1.val,c.2.1,c.2.2.2⟩

theorem finite_connected (n : ℕ) :
    {G : Instance F | G.vertices ≤ n ∧ Connected G ∧ 0 < G.edges}.Finite := by
  classical
  have hc : Finite (Code F n) := by unfold Code; infer_instance
  refine (Set.finite_range (readCode F n)).subset ?_
  rintro G ⟨hv,_,_⟩
  have he : G.edges ≤ ∑ i, F.degree (G.graph.label i) := by
    rw [G.graph.handshake, Fintype.card_fin, Fintype.card_empty]
    omega
  exact ⟨⟨⟨_,Nat.lt_succ_of_le hv⟩,G.graph.label,⟨_,Nat.lt_succ_of_le he⟩,G.graph.pin⟩,rfl⟩

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
private theorem retype_eval {I V E B : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {r s : I → ℕ} (eq : r = s) (g : Wiring r V E B)
    (f : (i : I) → (Fin (r i) → D) → ℂ) (k : (i : I) → (Fin (s i) → D) → ℂ)
    (e : ∀ i, HEq (f i) (k i)) : (retype eq g).eval k = g.eval f := by
  subst s
  have : f = k := funext fun i => eq_of_heq (e i)
  subst k
  rfl

theorem refill_eval (x : FormatCoordinates F → ℂ) (hx : ∀ z, IsAlgebraic ℚ (x z))
    (g : Gadget F) : (refill F x hx g).eval = formatGadgetValue F g x := by
  apply retype_eval (same_degrees F x hx) g.graph (formatWeight F x) (withEntries F x hx).table
  intro i
  cases i <;> rfl

variable [Nonempty D]

/-- The vertex bound and the set of tested graphs depend only on the
format. The same conclusion holds with the connected-base criterion
on the left by directed_iff_connected. -/
theorem finite_connected_tests :
    ∃ S : Finset (Instance F), (∀ G ∈ S, Connected G ∧ 0 < G.edges) ∧
      ∀ (x : FormatCoordinates F → ℂ) (hx : ∀ z, IsAlgebraic ℚ (x z)),
        Directed.Passes (withEntries F x hx) ↔
          ∀ G ∈ S, ∀ R : Representative (refill F x hx G), R.val ≠ 0 → R.Matched := by
  classical
  obtain ⟨L,hL⟩ := finite_gadget_tests F
  let N := L.sup (fun g => g.vertices)
  let B := finite_connected F N
  refine ⟨B.toFinset,fun G h => (B.mem_toFinset.mp h).2,fun x hx => ⟨?_,?_⟩⟩
  · intro hp G _
    exact directed_iff_matched.mp hp _
  intro test g
  obtain ⟨t,rfl⟩ := refill_surjective F x hx g
  rw [refill_eval]
  refine (hL x).mp ?_ t
  intro u hu
  rw [← refill_eval F x hx]
  by_contra fail
  obtain ⟨H,hn,hc,he,_,R,hr,bad⟩ := connected_obstruction _ fail
  obtain ⟨G,rfl⟩ := refill_surjective F x hx H
  have hs : G ∈ B.toFinset :=
    B.mem_toFinset.mpr ⟨hn.trans (Finset.le_sup (f := fun g : Gadget F => g.vertices) hu),(refill_connected F x hx G).mp hc,he⟩
  exact bad (test G hs R hr)

end Holant.Many
