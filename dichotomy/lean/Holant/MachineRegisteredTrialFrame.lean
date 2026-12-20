import Holant.MachineRegisteredTrialDatum
import Holant.MachineRegisteredTrialLabels
import Holant.ResidueTerminalAnchorMenuCover
import Holant.ResidueTerminalAnchorStep
import Holant.ClassicalRouteVisitComparison
import Holant.ResidueTerminalVisitTrace

/-! The start and reset keys read the endpoint sectors in an arbitrary
trial frame. The actual labels use one assignment across repeated visits. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)

  (x : X)

omit [(x : X) → Fintype (J x)]

local notation "W₀" => (model x).model.scan.Selection

local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)
  (datum : heads.TrialDatum joint x)

local notation "native₀" => (datum.frame)

theorem datum_anchor_read (s : (W₀).Formal) (j : ((W₀).item s.1).J) :
    Option.Rel (Transferred (read₀ (native₀ s) (native₀ s)))
      ((namedAnchor name₀ H₀ s).key j)
      (Data.routeAnchor heads.routeTable e₀ x (routeFormalEnd (model := model) x s) (name₀ s j)) := by
  have live : Data.routeProjector heads.routeTable e₀ x (routeFormalEnd (model := model) x s)
      (name₀ s j) ≠ 0 := (heads.encodePoint_present x (pointAt s j)).2
  rw [namedAnchor_key,namedProjections,Pauli.Route.padSectors_name,Data.routeAnchor,ite_eq_right live]
  apply Option.Rel.some
  refine ⟨rfl,rfl,?_⟩
  have a := datum.sector (pointAt s j)
  exact Pauli.Route.Comparison.pure_visit (ν := ν₀) (j := (θ x).toRingHom) e₀
    (native₀ s) (native₀ s) a a

include large in

omit [∀ (x : X), CharP (Ω x) (p x)] in
theorem datum_reset_read (u v : (W₀).Point) :
    read₀ (native₀ (formalAt u)) (native₀ (formalAt v))
      ((Z ((W₀).pointSpace u) ((W₀).pointSpace v)).submatrix
        ((e₀).prodCongr e₀) ((e₀).prodCongr e₀))
      (Z (heads.pointProjector x (heads.encodePoint x u))
        (heads.pointProjector x (heads.encodePoint x v))) := by
  have reset : (Z ((W₀).pointSpace u) ((W₀).pointSpace v)).submatrix
      ((e₀).prodCongr e₀) ((e₀).prodCongr e₀) =
      Z (((W₀).pointSpace u).submatrix e₀ e₀) (((W₀).pointSpace v).submatrix e₀ e₀) := by
    have tr : (((W₀).pointSpace v).submatrix e₀ e₀).trace = ((W₀).pointSpace v).trace :=
      (e₀).sum_comp (fun a => ((W₀).pointSpace v) a a)
    ext a b
    simp only [Z,Matrix.submatrix_apply,Matrix.of_apply,Equiv.prodCongr_apply,tr]
    rfl
  rw [reset]
  apply Pauli.Route.Comparison.reset_visit (ν := ν₀) (j := (θ x).toRingHom) e₀
    (native₀ (formalAt u)) (native₀ (formalAt v))
    (datum.sector u) (datum.sector v)
  let b := Pauli.Route.numberedGauge e₀ (native₀ (formalAt v)).2
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,b.vu,Matrix.one_mul,trace_map_exchange]
  have live := heads.encodePoint_present x v
  exact (map_ne_zero (θ x).toRingHom).mpr
    (heads.routeProjector_support joint large x _ _ live.1 live.2).unit

variable (a : (model x).model.scan.Selection.Formal)
  {s : End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))}
  (hs : routeFormalEnd (model := model) x a = s)

local notation "rel₀" => Transferred (read₀ (native₀ a) (native₀ a))
local notation "row₀" => (namedAnchor name₀ H₀ a)

include hs

theorem datum_anchor_covers :
    (∀ j ∈ Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire s⟩,
      ∀ key,Data.routeAnchor heads.routeTable e₀ x s j = some key →
      ∃ u,Option.Rel rel₀ ((row₀).key u) (some key)) ∧
    (∀ u key,(row₀).key u = some key → ∃ j ∈
      Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire s⟩,
      Option.Rel rel₀ (some key) (Data.routeAnchor heads.routeTable e₀ x s j)) := by
  subst s
  exact heads.routeAnchor_physical_covers x a rel₀ (row₀).key (heads.datum_anchor_read joint x datum a)

theorem datum_anchor_chosen {w : ℕ} (bound : d ≤ w) (q : heads.PointBlocks x) :
    Option.Rel rel₀ ((row₀).key (heads.trialLabels x bound q a.1))
      (Data.routeAnchor heads.routeTable e₀ x s
        (Data.TerminalAlphabet.selected heads.P (h := bound) x q ((S x).formalWire s))) := by
  subst s
  rw [← heads.trial_anchor_label x bound a q]
  exact heads.datum_anchor_read joint x datum a _

end Holant.Oracle.Modular.TerminalProjectors
