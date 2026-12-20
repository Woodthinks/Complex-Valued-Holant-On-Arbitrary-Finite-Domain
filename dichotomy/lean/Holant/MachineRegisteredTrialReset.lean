import Holant.MachineRegisteredTrialAnchors
import Holant.ResidueTerminalVisitTrace

/-! The product step uses the same projectors at both ends. The target trace remains invertible after numbering and the native gauge change. -/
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
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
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
local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "native₀" => ((book x).formalNativeSpinFrame (model x).playback (model x).gauge)
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x
local notation "hF₀" => (heads.bookInput_flat book x)

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)


include joint large

omit [(x : X) → Fintype (J x)] in
theorem trial_reset_read (u v : (W₀).Point) :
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
    (heads.trial_point_along book x large u) (heads.trial_point_along book x large v)
  let b := Pauli.Route.numberedGauge e₀ (native₀ (formalAt v)).2
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,b.vu,Matrix.one_mul,trace_map_exchange]
  have live := heads.encodePoint_present x v
  exact (map_ne_zero (θ x).toRingHom).mpr
    (heads.routeProjector_support joint large x _ _ live.1 live.2).unit


end Holant.Oracle.Modular.TerminalProjectors
