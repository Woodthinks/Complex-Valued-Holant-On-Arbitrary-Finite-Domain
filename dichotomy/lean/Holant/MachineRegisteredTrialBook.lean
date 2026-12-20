import Holant.MachineRegisteredTrialDatum
import Holant.MachineRegisteredTrialAnchors
import Holant.ResidueTerminalActualBond

/-! The original book and a flat replacement with the same occupied rows and bond positions give admissible trial data. -/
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
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "W₀" => (model x).model.scan.Selection
local notation "f₀" => heads.bookInput book x
local notation "native₀" => ((book x).formalNativeSpinFrame (model x).playback (model x).gauge)

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "hF₀" => (heads.bookInput_flat book x)

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

def nativeTrial : heads.TrialDatum joint x where
  f := f₀
  flat := hF₀
  live v i j a := heads.physicalVisitRequest_live_iff joint book x ((W₀).point v a i) a j
  paired v i j a c r :=
    (heads.physicalVisitRequest_bond_match joint book x ((W₀).point v a i) a c r j (large x)).mpr
  frame := native₀
  source _ := rfl
  sector := heads.trial_point_along book x large

omit [(x : X) → Fintype (J x)] in
theorem nativeTrial_measured (read : heads.TrialPureRead joint book selected x) :
    heads.TrialMeasured joint selected x (heads.nativeTrial joint book x large) := read

def ordinaryTrialOfBook (f : Pauli.LocalKet (ports (G x)) (fun _ => D)) (flat : (W₀).Flat f)
    (occupied : ∀ v a,(W₀).ketAt f v a ≠ 0 ↔ (W₀).ketAt f₀ v a ≠ 0)
    (preserves : ∀ v a (i j : (W₀).Positions v) (c c' : ℂ)
      (r : Change.Ready (c • (W₀).ketAt f v a)) (r' : Change.Ready (c' • (W₀).ketAt f₀ v a)),
      r.Bond i j → r'.Bond i j) : heads.TrialDatum joint x := by
  refine heads.ordinaryTrial joint x f flat ?_ ?_
  · intro v i j a
    exact (heads.physicalVisitRequest_live_iff joint book x ((W₀).point v a i) a j).trans
      (occupied v a).symm
  · intro v i j a c r h
    have live : (W₀).ketAt f v a ≠ 0 := fun hz => Change.ready_live r (by rw [hz,smul_zero])
    obtain ⟨c',_,ready⟩ := (hF₀).ready v
    have r' := ready a ((occupied v a).mp live)
    exact (heads.physicalVisitRequest_bond_match joint book x ((W₀).point v a i) a _ r' j
      (large x)).mpr (preserves v a i j c _ r r' h)

end Holant.Oracle.Modular.TerminalProjectors
