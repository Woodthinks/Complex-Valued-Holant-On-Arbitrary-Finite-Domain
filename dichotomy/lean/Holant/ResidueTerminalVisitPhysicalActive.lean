import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ResidueTerminalPointWire

/-! The physical source and exit of a visit supply the two actual
nonzero slot projectors tested by the numerical route. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart
  Oracle.Tour Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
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
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_active (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) (source : a u.1.2 = u.2.1)
    (different : (⟨u.1.2,u.2.2⟩ : (W).Positions u.1.1) ≠ j) :
    heads.visitActive (heads.physicalVisitRequest x u a j) := by
  let q := heads.physicalVisitRequest x u a j
  let target := (W).point u.1.1 a j
  have peer := heads.encodePoint_peer x target
  have finish : q.finish = (heads.encodePoint x ((W).peer target)).1 := by
    have exit := heads.physicalVisitRequest_exit x u a j
    have first := congrArg Prod.fst peer
    dsimp only at first
    rw [first,← exit]
    simp [formalFlip,q]
    rfl
  have targetLabel : visitTarget q = (heads.encodePoint x ((W).peer target)).2 := by
    rw [congrArg Prod.snd peer]
    exact heads.physicalVisitRequest_target_point x u a j
  have startLabel : visitSource q = (heads.encodePoint x u).2 :=
    heads.physicalVisitRequest_source_point x u a j source
  have start : q.start = (heads.encodePoint x u).1 :=
    heads.physicalVisitRequest_start x u a j
  refine ⟨heads.physicalVisitRequest_local x u a j different,?_,?_⟩
  · have present := (heads.encodePoint_present x u).2
    change Data.routeProjector heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x q.start (visitSource q) ≠ 0
    rw [start,startLabel]
    exact present
  · have present := (heads.encodePoint_present x ((W).peer target)).2
    change Data.routeProjector heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x q.finish (visitTarget q) ≠ 0
    rw [finish,targetLabel]
    exact present

end Holant.Oracle.Modular.TerminalProjectors
