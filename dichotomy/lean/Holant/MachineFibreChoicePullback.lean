import Holant.ScalarCoverChoicePull
import Holant.ResidueTerminalPhysicalBond
import Holant.MachineFibreJointDegree
import Holant.ProofSharing

/-! Pulling a wire-sector assignment back along an input map preserves the
physical points, registered ends and bonds attached to that assignment. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

/-- Spell the formal degree using the terminal model's own index family. -/
abbrev choiceFormalDegree
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
    (pick : ∀ x,(S x).C → Fin d)
    (live : ∀ x c,heads.P ⟨x,c⟩ (pick x c) ≠ 0) :=
  Data.formalJointDegree joint pick live

variable {Y : Type} {code : Y → Word} (r : Y → X) (hr : Computes code (fun y => enc (r y)))

variable (y : Y)
  (choice : ((terminalData T G ρ e i₀ z) (r y)).C → Fin (Fintype.card D))
  (f : ∀ v,Change.Config (Pauli.Local (ports (G (r y))) (fun _ => D) v) → ℂ)

local notation "pull₀" => (heads.pull r hr)
local notation "W" => (model (r y)).model.scan.Selection

private theorem pulled_point_code (u : (W).Point) :
    (pull₀).encodePoint y u = heads.encodePoint (r y) u := by
  as_shared_lemma =>
    apply Prod.ext <;> rfl

private theorem pulled_point_test (s : Data.FormalEnd (S (r y)) d) (u : (W).Point) :
    (pull₀).encodePoint y u = (pull₀).choicePoint y choice s ↔
      heads.encodePoint (r y) u = heads.choicePoint (r y) choice s := by
  rw [heads.pulled_point_code r hr y u]
  rfl

theorem pull_choiceHit (s : Data.FormalEnd (S (r y)) d) :
    (pull₀).choiceHit y choice f s ↔ heads.choiceHit (r y) choice f s :=
  exists_congr fun u => and_congr (heads.pulled_point_test r hr y choice s u) Iff.rfl

theorem pull_choiceEdge (s t : Data.FormalEnd (S (r y)) d) :
    (pull₀).choiceEdge y choice f s t ↔ heads.choiceEdge (r y) choice f s t :=
  exists_congr fun u => exists_congr fun v =>
    and_congr (heads.pulled_point_test r hr y choice s u)
      (and_congr (heads.pulled_point_test r hr y choice t v) Iff.rfl)

end Holant.Oracle.Modular.TerminalProjectors
