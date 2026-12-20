import Holant.ScalarCoverPointPanel
import Holant.ScalarCoverPanelIdentity

/-! Fill unused slots with the matrix identity of their selected
sector. The program branches only on the physical marking test. -/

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


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
local notation "Head" => Data.HeadRequest S
local notation "source₀" => (Data.wireIndex S).inspect enc


theorem selected_projector_read {Y : Type} {code : Y → Oracle.Word} (r : Y → Head)
    (j : Y → Fin d) (hr : Computes code (fun y => source₀ (r y))) (hj : Tests code j) :
    MatRead code (l.pull (fun y => (r y).1)) (fun y => heads.P (r y) (j y)) := by
  intro a b
  apply hj.casesOn
  intro k
  exact ((heads.pRead k a b).read (fun y : {y // j y = k} => r y.val)
    (hr.pullback Subtype.val)).cong fun y => congrArg (fun t => heads.P (r y.val) t a b) y.property.symm

variable (panel : heads.MarkedPointPanel)

def completedLine (q : Head) (t : Fin d) (j : Cut.Used (heads.P q))
    (i : Fin (heads.pointCount q.1 q.2 t j.val)) : Relay.Label D (J q.1) :=
  if h : heads.PointMarked q t j.val then panel.Q q t j h i
  else Weyl.sectorLine (heads.P q j.val)

variable (ops : l.RingOps false (fun _ => True) enc)
  (marked : ∀ t j, Tests ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (fun q => heads.PointMarked q t j))

include ops marked in
theorem completedLine_read {Y : Type} {code : Y → Oracle.Word} (r : Y → Head) (t : Fin d)
    (j : ∀ y,Cut.Used (heads.P (r y)))
    (i : ∀ y,Fin (heads.pointCount (r y).1 (r y).2 t (j y).val))
    (hr : Computes code (fun y => source₀ (r y))) (hj : Tests code (fun y => (j y).val))
    (hi : Counts code (fun y => (i y).val)) :
    MatRead code (l.pull (fun y => (r y).1))
      (fun y => heads.completedLine panel (r y) t (j y) (i y)) := by
  let live := fun y => heads.PointMarked (r y) t (j y).val
  have test : Tests code live := by
    apply (Known.all (fun k => (hj.eq (.const _ k)).imp ((marked t k).read r hr))).iff
    intro y
    exact ⟨fun h => h _ rfl,fun h _ eq => eq ▸ h⟩
  intro a b
  apply Builds.cases live test
  · let u : {y // live y} → Y := Subtype.val
    refine (panel.read (r ∘ u) t (fun y => j y.val) (fun y => y.property) (fun y => i y.val)
      (hr.read u (.identity _)) (hj.read u (.identity _)) (hi.read u (.identity _)) a b).cong ?_
    intro y
    exact congrArg (fun M : Relay.Label D (J (r y.val).1) => M a b)
      (show heads.completedLine panel (r y.val) t (j y.val) (i y.val) = _ from
        dite_eq_left y.property).symm
  · let u : {y // ¬live y} → Y := Subtype.val
    have known := heads.selected_projector_read r (fun y => (j y).val) hr hj
    have unit := MatRead.sectorLine (ops.read (fun y => (r y).1)
      ((Data.wireIndex S).origin.read r hr)) known
    refine ((unit a b).read u (.identity _)).cong ?_
    intro y
    exact congrArg (fun M : Relay.Label D (J (r y.val).1) => M a b)
      (show heads.completedLine panel (r y.val) t (j y.val) (i y.val) = _ from
        dite_eq_right y.property).symm

def completePanel {p : X → ℕ} [∀ x,CharP (Ω x) (p x)]
    (large : ∀ x,d < p x) : heads.PointPanel where
  line := panel.line
  Q := heads.completedLine panel
  holds q t j i := by
    unfold completedLine
    split
    · exact panel.holds q t j _ i
    · rename_i absent
      unfold pointHolds pointLine
      rw [dite_eq_right absent]
      exact sectorLine_measured (a:=terminalFrame model q) (large q.1)
        (terminalHead model q).U.panel.sectors (heads.tag q j) (heads.scalar q j)
  read := heads.completedLine_read panel ops marked

end Holant.Oracle.Modular.TerminalProjectors
