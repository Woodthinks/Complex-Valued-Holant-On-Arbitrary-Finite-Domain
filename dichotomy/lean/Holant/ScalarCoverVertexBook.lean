import Holant.ScalarCoverVertexCoords
import Holant.ScalarCoverVertexValue
import Holant.ScalarCoverProbeBook
import Holant.MachineRegisteredPortTest

/-! The eigenvalue test preserves the scalar and its support in the
same local chart as the executable packet test. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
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
local notation "row₀" => (heads.choiceLocalRow x pick₀ use₀ v)

open Pauli.Sites.Selection.Plan.Viewed

local notation "input₀" => (heads.bookInput book x)
local notation "ket₀" => ((W).ketAt input₀ v row₀)
local notation "test₀" => heads.pointSiteTest x pop bound input₀ q u v
local notation "expect₀" => heads.pointExpectation x pop input₀ q u v

variable {p : ℕ} [CharP (Ω x) p] (large : Fintype.card D < p)

local notation "ν₀" => (n₀).place
local notation "letters₀" => heads.siteLetter x pop bound q u v large

theorem siteLetter_expectation (aligned : heads.siteAligned x bound q u v) (live : (ket₀) ≠ 0)
    {A₀ : Type} [Fintype A₀] {X₀ Y₀ : A₀ → Ω x} {N₀ : Matrix A₀ A₀ (Ω x)}
    (residue : Follows X₀ Y₀ N₀) (norm : Y₀ ⬝ᵥ X₀ = 1)
    (matchLine : let f₀ := (ν₀).reduce ∘ (book x).bookLift v ⟨row₀,live⟩
      ∀ c : Ω x,(Weyl.liftedTensor (letters₀)).map (ν₀).reduce *ᵥ f₀ = c • f₀ ↔
        N₀ *ᵥ X₀ = c • X₀)
    (action : N₀ *ᵥ X₀ ≠ 0) :
    ∃ a : (ν₀).A,(ν₀).A.subtype a =
      incidenceGauge (G x) (heads.lineScale x pop bound q u large) v * (expect₀) ∧
      (ν₀).reduce a = Y₀ ⬝ᵥ (N₀ *ᵥ X₀) ∧ ((ν₀).reduce a ≠ 0 ↔ (test₀)) := by
  let a : Occupied W input₀ v := ⟨row₀,live⟩
  let U := Weyl.liftedTensor (letters₀)
  let h := heads.lineGauge x pop bound q u v large
  have info := heads.pointExpectation_book book x pop bound q u v aligned live
  have ket : (ν₀).A.subtype ∘ (book x).bookLift v a = ((book x).table v).g a :=
    funext ((book x).bookLift_complex v a)
  have dual : (ν₀).A.subtype ∘ (book x).starBookLift v a =
      star ((ν₀).A.subtype ∘ (book x).bookLift v a) := by
    rw [ket]
    exact funext ((book x).starBookLift_complex v a)
  have result := Follows.scaled_expectation (ν₀) _ _ U ((book x).probe_norm v a) dual h
    (heads.siteLetter_up book x pop bound q u v large aligned live)
    (by rw [ket]; exact info.2.1) residue norm matchLine action
  rw [ket] at result
  rw [← heads.lineGauge_val,info.2.2,info.1]
  exact result

end Holant.Oracle.Modular.TerminalProjectors
