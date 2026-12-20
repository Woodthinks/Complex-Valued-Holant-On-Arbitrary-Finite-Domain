import Holant.ResidueTerminalPointWire
import Holant.MachineFibreReachBond

/-! Pull the actual physical hlocal bonds and registration closure onto
the formal ends selected by one numerical wire-sector assignment. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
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

def choicePoint (s : Data.FormalEnd (S x) d) : Data.TerminalPoint S d d x :=
  let _ := heads
  (s,choice ((S x).formalWire s))

def choiceEdge (s t : Data.FormalEnd (S x) d) : Prop :=
  ∃ u v : (W).Point,heads.encodePoint x u = heads.choicePoint x choice s ∧
    heads.encodePoint x v = heads.choicePoint x choice t ∧ (W).localBond f u v

def choiceHit (s : Data.FormalEnd (S x) d) : Prop :=
  ∃ u : (W).Point,heads.encodePoint x u = heads.choicePoint x choice s ∧ (W).hit f u

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_symm {s t : Data.FormalEnd (S x) d} (h : heads.choiceEdge x choice f s t) :
    heads.choiceEdge x choice f t s := by
  obtain ⟨u,v,hu,hv,bond⟩ := h
  exact ⟨v,u,hv,hu,bond.flip⟩

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_iff_pointLocalBond
    {live bond : Data.TerminalAlphabet.VisitRequest S d d → Prop}
    (hlocal : ∀ u v : (W).Point,
      heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔ (W).localBond f u v)
    (s t : Data.FormalEnd (S x) d) :
    heads.choiceEdge x choice f s t ↔
      heads.pointLocalBond live bond x (heads.choicePoint x choice s) (heads.choicePoint x choice t) := by
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    rw [← hu,← hv]
    exact (hlocal u v).mpr h
  · intro h
    obtain ⟨u,hu⟩ := heads.encodePoint_onto_present x (heads.choicePoint x choice s) h.1
    obtain ⟨v,hv⟩ := heads.encodePoint_onto_present x (heads.choicePoint x choice t) h.2.1
    refine ⟨u,v,hu,hv,?_⟩
    apply (hlocal u v).mp
    rwa [hu,hv]

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_proper {s t : Data.FormalEnd (S x) d} (h : heads.choiceEdge x choice f s t) : s ≠ t := by
  obtain ⟨u,v,hu,hv,bond⟩ := h
  intro equal
  have formal : (⟨u.1,u.2.2⟩ : (W).Formal) = ⟨v.1,v.2.2⟩ := by
    apply routeFormalEnd_injective (model := model) x
    exact (congrArg Prod.fst hu).trans (equal.trans (congrArg Prod.fst hv).symm)
  exact Pauli.Sites.Selection.localBond.formal_ne (W) f bond formal

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_sameSite {s t : Data.FormalEnd (S x) d} (h : heads.choiceEdge x choice f s t) :
    (S x).formalOwner s = (S x).formalOwner t := by
  obtain ⟨u,v,hu,hv,bond⟩ := h
  have a : (S x).formalIncidence s = u.1 := by
    have e := congrArg (fun p : Data.TerminalPoint S d d x => (S x).formalIncidence p.1) hu
    simpa [choicePoint,encodePoint,routeFormalEnd_incidence] using e.symm
  have b : (S x).formalIncidence t = v.1 := by
    have e := congrArg (fun p : Data.TerminalPoint S d d x => (S x).formalIncidence p.1) hv
    simpa [choicePoint,encodePoint,routeFormalEnd_incidence] using e.symm
  change ((S x).formalIncidence s).1 = ((S x).formalIncidence t).1
  rw [a,b]
  exact bond.same_vertex

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_unique (hf : (W).Flat f) {s t r : Data.FormalEnd (S x) d}
    (h : heads.choiceEdge x choice f s t) (g : heads.choiceEdge x choice f s r) : t = r := by
  obtain ⟨u,v,hu,hv,first⟩ := h
  obtain ⟨u',w,hu',hw,second⟩ := g
  have same : u = u' := heads.encodePoint_injective x (hu.trans hu'.symm)
  subst u'
  have formal := (W).localBond_formal_unique (model x).model.restart.valid hf first second
  have endEq := congrArg (routeFormalEnd (model := model) x) formal
  exact (congrArg Prod.fst hv).symm.trans (endEq.trans (congrArg Prod.fst hw))

omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_hit {s t : Data.FormalEnd (S x) d} (h : heads.choiceEdge x choice f s t) :
    heads.choiceHit x choice f s ↔ heads.choiceHit x choice f t := by
  obtain ⟨u,v,hu,hv,bond⟩ := h
  constructor
  · rintro ⟨u',hu',hit⟩
    have same : u' = u := heads.encodePoint_injective x (hu'.trans hu.symm)
    subst u'
    exact ⟨v,hv,bond.hit.mp hit⟩
  · rintro ⟨v',hv',hit⟩
    have same : v' = v := heads.encodePoint_injective x (hv'.trans hv.symm)
    subst v'
    exact ⟨u,hu,bond.hit.mpr hit⟩

omit [(x : X) → Fintype (J x)] in
theorem choiceHit_flip (s : Data.FormalEnd (S x) d) :
    heads.choiceHit x choice f (formalFlip s) ↔ heads.choiceHit x choice f s := by
  have forward (s : Data.FormalEnd (S x) d) :
      heads.choiceHit x choice f s → heads.choiceHit x choice f (formalFlip s) := by
    rintro ⟨u,hu,hit⟩
    obtain ⟨R,wire⟩ := (W).to_peer u
    refine ⟨(W).peer u,?_,(wire.hit f).mp hit⟩
    rw [heads.encodePoint_peer x,hu]
    cases s
    rfl
  constructor
  · intro h
    have h' := forward (formalFlip s) h
    simpa [formalFlip] using h'
  · exact forward s

def choiceBondLayout (hf : (W).Flat f) (degree : Fin ((S x).formalSize d) → ℕ)
    (active : ∀ s t,heads.choiceEdge x choice f s t → 0 < degree s.1)
    (mate : ∀ i side,0 < degree i → ¬heads.choiceHit x choice f (i,side) →
      ∃ t,heads.choiceEdge x choice f (i,side) t) : BondLayout (S x) d :=
  BondLayout.fromReach (heads.choiceEdge x choice f) (heads.choiceHit x choice f) degree
    (fun _ _ h => heads.choiceEdge_proper x choice f h)
    (fun _ _ h => heads.choiceEdge_symm x choice f h)
    (fun _ _ _ h g => heads.choiceEdge_unique x choice f hf h g)
    (fun _ _ h => heads.choiceEdge_sameSite x choice f h) active mate
    (fun _ _ h => heads.choiceEdge_hit x choice f h)
    (fun i => (heads.choiceHit_flip x choice f (i,false)).symm)

omit [(x : X) → Fintype (J x)] in
theorem choiceBondLayout_retained (hf : (W).Flat f) (degree : Fin ((S x).formalSize d) → ℕ)
    (active : ∀ s t,heads.choiceEdge x choice f s t → 0 < degree s.1)
    (mate : ∀ i side,0 < degree i → ¬heads.choiceHit x choice f (i,side) →
      ∃ t,heads.choiceEdge x choice f (i,side) t) (i : Fin ((S x).formalSize d)) :
    (heads.choiceBondLayout x choice f hf degree active mate).IsRetained i ↔
      0 < degree i ∧ heads.choiceHit x choice f (i,false) :=
  BondLayout.fromReach_retained_iff (heads.choiceEdge x choice f) (heads.choiceHit x choice f) degree
    (fun _ _ h => heads.choiceEdge_proper x choice f h)
    (fun _ _ h => heads.choiceEdge_symm x choice f h)
    (fun _ _ _ h g => heads.choiceEdge_unique x choice f hf h g)
    (fun _ _ h => heads.choiceEdge_sameSite x choice f h) active mate
    (fun _ _ h => heads.choiceEdge_hit x choice f h)
    (fun i => (heads.choiceHit_flip x choice f (i,false)).symm) i

end Holant.Oracle.Modular.TerminalProjectors
