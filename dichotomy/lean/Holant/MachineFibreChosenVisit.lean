import Holant.MachineFibrePointGuide

/-! A trial reads one globally chosen sector on each wire. In
particular the exit of a visit uses the label of the opposite port,
also when the visit returns to the same vertex. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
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
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc


variable (x : X) (choice : ((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
local notation "ends" => Data.FormalEnd (S x) d
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

def chosenVisit (s t : ends) : Q :=
  let _ := heads
  ⟨x,s,t,fun i => choice ((S x).pin ⟨((S x).formalIncidence s).1,i⟩).1⟩

omit [(x : X) → Fintype (J x)] in
theorem chosenVisit_source (s t : ends) :
    visitSource (heads.chosenVisit x choice s t) = choice ((S x).formalWire s) :=
  congrArg choice (congrArg Prod.fst ((S x).pin.apply_symm_apply ((S x).formalWire s,s.2)))

private theorem visit_port_cast {V : Type} {I : V → Type} {B : Type}
    (g : (Σ v,I v) → B) {u v : V} (e : u = v) (i : I u) :
    g ⟨v,e ▸ i⟩ = g ⟨u,i⟩ := by
  subst v
  rfl

omit [(x : X) → Fintype (J x)] in
theorem chosenVisit_target (s t : ends) (h : (S x).formalVisit s t) :
    visitTarget (heads.chosenVisit x choice s t) = choice ((S x).formalWire t) := by
  let u := formalFlip t
  have eq : (S x).visitOwner u = (S x).visitOwner s := h.1.symm
  change (S x).visitExitLabel s t (fun i => choice ((S x).pin ⟨((S x).formalIncidence s).1,i⟩).1) = _
  rw [visitExitLabel,dite_eq_left eq]
  exact (visit_port_cast (fun i => choice ((S x).pin i).1) eq ((S x).visitPort u)).trans
    (congrArg choice (congrArg Prod.fst ((S x).pin.apply_symm_apply ((S x).formalWire u,u.2))))

omit [(x : X) → Fintype (J x)] in
theorem chosen_slot_present (s t : ends) (same : s.1 = t.1) (j : Fin d)
    (present : heads.pointPresent x (s,j))
    (chosen : ∀ c,heads.P ⟨x,c⟩ (choice c) ≠ 0) :
    Data.routeProjector heads.routeTable num x t (choice ((S x).formalWire t)) ≠ 0 := by
  have found : ∃ i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I,
      slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s := by
    by_contra! miss
    have absent := heads.routeAnchor_absent x s j num miss
    have nz : Data.routeProjector heads.routeTable num x s j ≠ 0 := present.2
    simp [Data.routeAnchor,nz] at absent
  rcases s with ⟨s,u⟩
  rcases t with ⟨t,v⟩
  change s = t at same
  subst t
  obtain ⟨i,hi⟩ := found
  have live := heads.routeAnchor_live x (s,v) ⟨_,chosen _⟩ num i hi
  intro zero
  simp [Data.routeAnchor,zero] at live

end Holant.Oracle.Modular.TerminalProjectors
