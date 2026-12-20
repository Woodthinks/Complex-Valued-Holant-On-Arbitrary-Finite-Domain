import Holant.ResidueTerminalReachRead
import Holant.ResidueTerminalChoicePointRead
import Holant.MachineFusePull

/-! Read registration of each selected formal slot by the actual
physical point's propagation closure. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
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
local notation "W" => (fun x => (model x).model.scan.Selection)

omit [(x : X) → Fintype (J x)] in
theorem choice_hit_read (live bond : Q → Prop) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond)
    (choice : ∀ x,(S x).C → Fin d)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (f : ∀ x v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (start : ∀ x u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔ (W x).starts (f x) u)
    (edge : ∀ x u v,heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W x).link (f x) u v)
    {Y : Type} {source : Y → Word} (r : Y → X) (s : ∀ y,Data.FormalEnd (S (r y)) d)
    (hr : Computes source (fun y => enc (r y))) (hs : Tape source (fun _ => endCode) s) :
    Tests source (fun y => heads.choiceHit (r y) (choice (r y)) (f (r y)) (s y)) := by
  let program := heads.point_propagation_program live bond data ops arity liveRead bondRead
  have point := heads.choice_point_read data choice choiceRead r s hr hs
  have solved := (program.read r hr).solve point
  exact solved.iff fun y => (heads.choiceHit_iff_reachable live bond (r y) (choice (r y)) (f (r y))
    (start (r y)) (edge (r y)) (s y)).symm

omit [(x : X) → Fintype (J x)] in
theorem choice_edge_read (live bond : Q → Prop) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond)
    (choice : ∀ x,(S x).C → Fin d)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (f : ∀ x v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hlocal : ∀ x u v,heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W x).localBond (f x) u v)
    {Y : Type} {source : Y → Word} (r : Y → X) (s t : ∀ y,Data.FormalEnd (S (r y)) d)
    (hr : Computes source (fun y => enc (r y)))
    (hs : Tape source (fun _ => endCode) s) (ht : Tape source (fun _ => endCode) t) :
    Tests source (fun y => heads.choiceEdge (r y) (choice (r y)) (f (r y)) (s y) (t y)) := by
  let p (y : Y) := heads.choicePoint (r y) (choice (r y)) (s y)
  let q (y : Y) := heads.choicePoint (r y) (choice (r y)) (t y)
  have readP := heads.choice_point_read data choice choiceRead r s hr hs
  have readQ := heads.choice_point_read data choice choiceRead r t hr ht
  have pp := data.read_terminal_point r p hr readP
  have qq := data.read_terminal_point r q hr readQ
  have test := heads.point_local_bond_read live bond data ops arity liveRead bondRead r p q hr
    pp.1 pp.2 qq.1 qq.2
  exact test.iff fun y => (heads.choiceEdge_iff_pointLocalBond (r y) (choice (r y)) (f (r y))
    (hlocal (r y)) (s y) (t y)).symm

omit [(x : X) → Fintype (J x)] in
theorem choiceBondLayout_reads (live bond : Q → Prop) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond)
    (choice : ∀ x,(S x).C → Fin d)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (f : ∀ x v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hf : ∀ x,(W x).Flat (f x))
    (degree : ∀ x,Fin ((S x).formalSize d) → ℕ)
    (active : ∀ x s t,heads.choiceEdge x (choice x) (f x) s t → 0 < degree x s.1)
    (mate : ∀ x i side,0 < degree x i → ¬heads.choiceHit x (choice x) (f x) (i,side) →
      ∃ t,heads.choiceEdge x (choice x) (f x) (i,side) t)
    (degreeRead : ∀ {Y : Type} {source : Y → Word} (r : Y → X)
      (i : ∀ y,Fin ((S (r y)).formalSize d)), Computes source (fun y => enc (r y)) →
      Counts source (fun y => (i y).val) → Counts source (fun y => degree (r y) (i y)))
    (start : ∀ x u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔ (W x).starts (f x) u)
    (hlocal : ∀ x u v,heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W x).localBond (f x) u v) :
    BondLayout.Reads enc (fun x => heads.choiceBondLayout x (choice x) (f x) (hf x)
      (degree x) (active x) (mate x)) := by
  have edge (x : X) (u v : (W x).Point) :
      heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔ (W x).link (f x) u v :=
    heads.pointStep_iff_link x (f x) (hlocal x) u v
  apply BondLayout.readsFromReach data (fun x => heads.choiceEdge x (choice x) (f x))
    (fun x => heads.choiceHit x (choice x) (f x))
  · intro x s t
    rfl
  · exact heads.choice_edge_read live bond data ops arity liveRead bondRead choice choiceRead f hlocal
  · exact heads.choice_hit_read live bond data ops arity liveRead bondRead choice choiceRead f start edge
  · exact degreeRead

end Holant.Oracle.Modular.TerminalProjectors
