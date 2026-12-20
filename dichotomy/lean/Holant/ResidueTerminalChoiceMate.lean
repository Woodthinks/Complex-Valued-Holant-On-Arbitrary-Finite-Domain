import Holant.ResidueTerminalPhysicalBond
import Holant.ResidueTerminalLocalLabels

/-! A live global wire choice supplies a local row at each occupied
point; an unregistered point must then have its selected local mate. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "W" => (model x).model.scan.Selection

variable (choice : ((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
  (degree : Fin (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) → ℕ)

def choiceLocalRow (live : ∀ w,heads.P ⟨x,w⟩ (choice w) ≠ 0) (v : Fin (G x).vertices) : (W).LabelsAt v :=
  (heads.localLabels x v).symm ⟨fun i => choice ((Many.ends (G x) ⟨v,i⟩).1),
    fun i => live ((Many.ends (G x) ⟨v,i⟩).1)⟩

omit [(x : X) → Fintype (J x)] in
theorem choiceLocalRow_number (live : ∀ w,heads.P ⟨x,w⟩ (choice w) ≠ 0)
    (v : Fin (G x).vertices) (i : ports (G x) v) :
    (heads.localLabels x v (heads.choiceLocalRow x choice live v)).val i =
      choice ((Many.ends (G x) ⟨v,i⟩).1) := by
  exact congrFun (congrArg Subtype.val ((heads.localLabels x v).apply_symm_apply
    ⟨fun i => choice ((Many.ends (G x) ⟨v,i⟩).1),fun i => live ((Many.ends (G x) ⟨v,i⟩).1)⟩)) i

omit [(x : X) → Fintype (J x)] in
theorem choice_rows_ready (hf : (W).Flat f) (live : ∀ w,heads.P ⟨x,w⟩ (choice w) ≠ 0)
    (occupied : ∀ v,(W).ketAt f v (heads.choiceLocalRow x choice live v) ≠ 0)
    (u : (W).Point) (s : Data.FormalEnd (S x) d)
    (number : heads.encodePoint x u = heads.choicePoint x choice s) :
    ∃ (a : (W).LabelsAt u.1.1),a u.1.2 = u.2.1 ∧
      (∀ i,(heads.localLabels x u.1.1 a).val i = choice ((Many.ends (G x) ⟨u.1.1,i⟩).1)) ∧
      ∃ c : ℂ,Nonempty (Change.Ready (c • (W).ketAt f u.1.1 a)) := by
  let a := heads.choiceLocalRow x choice live u.1.1
  have endName : routeFormalEnd (model := model) x ⟨u.1,u.2.2⟩ = s := congrArg Prod.fst number
  have sector := congrArg Prod.snd number
  change heads.routeBlockNames x ⟨u.1,u.2.2⟩ u.2.1 = choice ((S x).formalWire s) at sector
  rw [← endName,routeFormalEnd_wire] at sector
  have label : a u.1.2 = u.2.1 := by
    apply (heads.routeBlockNames x ⟨u.1,u.2.2⟩).injective
    rw [← heads.localLabels_number x u.1.1 a u.1.2 u.2.2]
    exact (heads.choiceLocalRow_number x choice live u.1.1 u.1.2).trans sector.symm
  obtain ⟨c,_,ready⟩ := hf.ready u.1.1
  exact ⟨a,label,fun i => heads.choiceLocalRow_number x choice live u.1.1 i,c a,⟨ready a (occupied _)⟩⟩

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_mate
    (present : ∀ s : Data.FormalEnd (S x) d,0 < degree s.1 →
      heads.pointPresent x (heads.choicePoint x choice s))
    (row : ∀ (u : (W).Point) (s : Data.FormalEnd (S x) d),
      heads.encodePoint x u = heads.choicePoint x choice s →
      ∃ (a : (W).LabelsAt u.1.1),a u.1.2 = u.2.1 ∧
      (∀ i,(heads.localLabels x u.1.1 a).val i = choice ((Many.ends (G x) ⟨u.1.1,i⟩).1)) ∧
      ∃ c : ℂ,Nonempty (Change.Ready (c • (W).ketAt f u.1.1 a)))
    (i : Fin ((S x).formalSize d)) (side : Bool) (positive : 0 < degree i)
    (notHit : ¬heads.choiceHit x choice f (i,side)) :
    ∃ t,heads.choiceEdge x choice f (i,side) t := by
  obtain ⟨u,number⟩ := heads.encodePoint_onto_present x (heads.choicePoint x choice (i,side))
    (present (i,side) positive)
  have absent : ¬(W).hit f u := fun h => notHit ⟨u,number,h⟩
  obtain ⟨a,label,aligned,c,⟨ready⟩⟩ := row u (i,side) number
  have notFree : ¬ready.Free ⟨u.1.2,u.2.2⟩ := by
    intro free
    apply absent
    apply (Oracle.Propagation.closed ((W).starts f) ((W).link f)).1
    exact ((W).starts_at_point f u).mpr ⟨a,label,c,ready,free⟩
  have someBond : ∃ j,ready.Bond ⟨u.1.2,u.2.2⟩ j := by
    classical
    simpa [Change.Ready.Free] using notFree
  obtain ⟨j,bond⟩ := someBond
  let v := (W).point u.1.1 a j
  let t := (heads.encodePoint x v).1
  have target : heads.encodePoint x v = heads.choicePoint x choice t := by
    refine Prod.ext rfl ?_
    change heads.routeBlockNames x ⟨⟨u.1.1,j.1⟩,j.2⟩ (a j.1) =
      choice ((S x).formalWire (routeFormalEnd (model := model) x ⟨⟨u.1.1,j.1⟩,j.2⟩))
    rw [routeFormalEnd_wire,← heads.localLabels_number x u.1.1 a j.1 j.2]
    exact aligned j.1
  refine ⟨t,u,v,number,target,?_⟩
  exact ((W).localBond_at_point f u v).mpr ⟨a,label,c,ready,j,bond,rfl⟩

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_mate_of_occupied (hf : (W).Flat f)
    (live : ∀ w,heads.P ⟨x,w⟩ (choice w) ≠ 0)
    (occupied : ∀ v,(W).ketAt f v (heads.choiceLocalRow x choice live v) ≠ 0)
    (present : ∀ s : Data.FormalEnd (S x) d,0 < degree s.1 →
      heads.pointPresent x (heads.choicePoint x choice s))
    (i : Fin ((S x).formalSize d)) (side : Bool) (positive : 0 < degree i)
    (notHit : ¬heads.choiceHit x choice f (i,side)) :
    ∃ t,heads.choiceEdge x choice f (i,side) t :=
  heads.choiceEdge_mate x choice f degree present (heads.choice_rows_ready x choice f hf live occupied)
    i side positive notHit

end Holant.Oracle.Modular.TerminalProjectors
