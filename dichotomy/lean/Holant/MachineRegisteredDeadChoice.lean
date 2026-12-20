import Holant.MachineRegisteredPortTest
import Holant.ScalarCoverChoiceLayout

/-! A dead physical choice forces a vanishing local expectation. This
also disposes of simultaneous support without building a register over
the dead sector. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=UniformNormalMenus.bookPalette D b M N) (E:=UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

open Quadratic Quadratic.Follows Many.Local
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)
  (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  {w : ℕ} (bound : Fintype.card D ≤ w)
  (q : heads.PointBlocks x) (u : heads.PointLines x) (v : Fin (G x).vertices)
local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "use₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)

variable {p : X → ℕ} [∀ x,CharP (J x) (p x)] [∀ x,CharP (Ω x) (p x)]
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (square : (Fintype.card D)^2 < p x)

local notation "input₀" => (heads.bookInput book x)
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

include square in
theorem choiceOccupied_iff_all :
    heads.choiceOccupied bound joint ⟨x,q⟩ ↔
      ∀ v,(W).ketAt input₀ v (heads.choiceLocalRow x pick₀ use₀ v) ≠ 0 := by
  let Q := Data.TerminalAlphabet.Queries heads.P bound
  let src := Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound
  let r : Q → X := Sigma.fst
  have read : Computes src (fun y => enc (r y)) := Builds.first _ _
  let proj := heads.pull r read
  let frames := heads.pullJoint r read joint
  let q₀ : Q := ⟨x,q⟩
  exact proj.booked_choice_live_iff (p := fun y => p (r y)) frames (fun y => book (r y))
    (Data.TerminalAlphabet.chosen heads.P bound)
    (Data.TerminalAlphabet.chosen_live heads.P bound) q₀ square

include square in
theorem pointRatio_dead (aligned : heads.pointAligned x bound q u)
    (dead : ¬ heads.choiceOccupied bound joint ⟨x,q⟩) :
    heads.pointRatio x pop input₀ q u = 0 ∧ ¬ ∀ v,heads.pointSiteTest x pop bound input₀ q u v := by
  have miss := mt (heads.choiceOccupied_iff_all book x bound q joint square).mpr dead
  refine (not_forall.mp miss).elim fun v off => ?_
  have localOk := (heads.pointAligned_iff_site x bound q u).mp aligned v
  have zero := heads.pointExpectation_empty book x pop bound q u v localOk (not_not.mp off)
  rw [heads.pointRatio_product x pop bound q u input₀ aligned]
  exact ⟨Finset.prod_eq_zero (Finset.mem_univ v) zero,
    fun tests => (heads.pointSiteTest_iff book x pop bound q u v localOk).mp (tests v) zero⟩

end Holant.Oracle.Modular.TerminalProjectors
