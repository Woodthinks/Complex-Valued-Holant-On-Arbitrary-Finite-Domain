import Holant.MachineRegisteredPortProbe
import Holant.MachineRegisteredSiteTest
import Holant.ResidueTerminalBookLayout

/-! The normalized complex expectation in the finite book chart has the
same support as the guarded local test. Unoccupied blocks give zero. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical ComplexOrder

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

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
variable (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)
  (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  {w : ℕ} (bound : Fintype.card D ≤ w)
  (q : heads.PointBlocks x) (u : heads.PointLines x) (v : Fin (G x).vertices)
local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "use₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)
local notation "row₀" => (heads.choiceLocalRow x pick₀ use₀ v)
local notation "op₀" => packetOperator (Many.ends (G x)) (heads.pointProduct x pop u) v


open Pauli.Sites.Selection.Plan.Viewed

local notation "input₀" => (heads.bookInput book x)
local notation "ket₀" => ((W).ketAt input₀ v row₀)
local notation "chart₀" => (Book.packetChart (n₀).placement.slots v row₀)
local notation "test₀" => heads.pointSiteTest x pop bound input₀ q u v
local notation "expect₀" => heads.pointExpectation x pop input₀ q u v

theorem pointSiteTest_iff (aligned : heads.siteAligned x bound q u v) :
    (test₀) ↔ (expect₀) ≠ 0 := by
  unfold pointSiteTest pointExpectation
  rw [and_iff_right aligned,heads.pointSector_norm x bound q v input₀]
  by_cases live : (ket₀) ≠ 0
  · exact ⟨fun h => div_ne_zero h (dotProduct_star_self_eq_zero.not.mpr live),
      fun h off => h (by rw [off,zero_div])⟩
  · have zero : (ket₀) = 0 := not_not.mp live
    have num := packetExpectation_chart (Many.ends (G x)) input₀
      (heads.pointProduct x pop u) v ((W).grids v) row₀ (heads.probeSlots x pop bound q u v)
        (heads.probeSlots_expansion x pop bound q u v aligned)
    change _ = star (ket₀) ⬝ᵥ (kron (heads.probeSlots x pop bound q u v) *ᵥ (ket₀)) at num
    rw [num,zero]
    simp

theorem pointExpectation_empty (aligned : heads.siteAligned x bound q u v)
    (dead : (ket₀) = 0) : (expect₀) = 0 := by
  rw [heads.pointExpectation_slots x pop bound q u v input₀ aligned,dead]
  simp

theorem pointExpectation_book (aligned : heads.siteAligned x bound q u v)
    (live : (ket₀) ≠ 0) :
    let a : Occupied W input₀ v := ⟨row₀,live⟩
    let g := ((book x).table v).g a
    let T := (chart₀)ᴴ * (op₀) * (chart₀)
    (expect₀) = dualOf g ⬝ᵥ (T *ᵥ g) ∧ Follows g (dualOf g) T ∧
      ((test₀) ↔ (expect₀) ≠ 0) := by
  let a : Occupied W input₀ v := ⟨row₀,live⟩
  have move := ((book x).table v).packetChart_test a (op₀)
    (kron (heads.probeSlots x pop bound q u v)) (heads.probeSlots_expansion x pop bound q u v aligned)
  refine ⟨(heads.pointExpectation_slots x pop bound q u v input₀ aligned).trans move.1.symm,
    move.2.mpr ?_,heads.pointSiteTest_iff book x pop bound q u v aligned⟩
  exact heads.probeSlots_follows x pop bound q u v input₀ (heads.bookInput_flat book x)
    (fun _ => (book x).scaled.hit) live

end Holant.Oracle.Modular.TerminalProjectors
