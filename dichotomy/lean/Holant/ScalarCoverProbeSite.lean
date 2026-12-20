import Holant.ScalarCoverProbeSlots
import Holant.ScalarCoverProbeNumeric
import Holant.ScalarCoverProbeBook

/-! Agreement at one physical vertex. The zero row and the occupied
row are tested by the same numerical pair. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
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
  {b : ℕ} {M N R₀ : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=UniformNormalMenus.bookPalette D b M N) (E:=UniformNormalMenus.bookExclusions D b M N
        (UniformNormalMenus.coverExclusions D b M N R₀ positive)) (z x).2}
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
local notation "op₀" => packetOperator (Many.ends (G x)) (heads.pointProduct x pop u) v

open Pauli.Sites.Selection.Plan.Viewed

local notation "input₀" => (heads.bookInput book x)
local notation "ket₀" => ((W).ketAt input₀ v row₀)
local notation "chart₀" => (Book.packetChart (n₀).placement.slots v row₀)
local notation "test₀" => heads.pointSiteTest x pop bound input₀ q u v

open Oracle.Chart.Weyl Channel.Filtration.Controlled Descent
local notation "P₀" => (model x).playback
local notation "word₀" => ((n₀).placement.viewed.word v row₀)
local notation "primal₀" => (Descent.reduce (n₀).place (n₀).actualPrimal v)

theorem probeSite_iff (aligned : heads.siteAligned x bound q u v)
    (R : ports (G x) v → Matrix D D (J x))
    (lifts : ProbesAt (model:=model) (θ:=θ) x v R (heads.pointProduct x pop u)) :
    heads.probeTest x pick₀ v R ↔ (test₀) := by
  refine (heads.probe_vertex x pick₀ use₀ v R (heads.pointProduct x pop u) lifts).elim
    fun U hu => hu.elim fun V hv => hv.elim fun c measured => measured.2.2.trans ?_
  by_cases live : (ket₀) ≠ 0
  · let a : Occupied W input₀ v := ⟨row₀,live⟩
    let T₁ := (chart₀)ᴴ * (op₀) * (chart₀)
    have sector := heads.probe_book_restriction book x pop bound q u v aligned live
    have test := heads.pointExpectation_book book x pop bound q u v aligned live
    have comparison := probe_on_chart word₀ (n₀).place U V T₁ c _ (op₀) (chart₀) _
      ((P₀).probe_phase_unit v row₀) ((P₀).probe_chart v row₀) measured.1 measured.2.1
      sector.1 sector.2.1 primal₀
    refine comparison.2.2.trans (((book x).probe_expectation v a T₁ _ _ c
      comparison.1 comparison.2.1 sector.2.2 test.2.1).trans ?_)
    exact (test.2.2.trans (congrArg (fun z => z ≠ 0) test.1).to_iff).symm
  · have dead := not_not.mp live
    have zero : (primal₀ ∘ word₀) = 0 :=
      funext ((book x).reduced_actualPrimal_zero_of_ket_zero v row₀ dead)
    have off : ¬ (test₀) := fun h =>
      (heads.pointSiteTest_iff book x pop bound q u v aligned).mp h
        (heads.pointExpectation_empty book x pop bound q u v aligned dead)
    exact iff_of_false (ProbeRay.empty_word word₀ _ primal₀ zero) off

end Holant.Oracle.Modular.TerminalProjectors
