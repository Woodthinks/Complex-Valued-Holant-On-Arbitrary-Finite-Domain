import Holant.ScalarCoverSiteGauge
import Holant.ResidueTerminalMaskBook
import Holant.MachineTerminalChoiceOccupied

/-! An active choice is recognized by the searched sector tables,
even when it contains a single dead local row. The book protects a
nonzero native coordinate on every occupied row. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed


open Descent Channel.Filtration.Physical Pauli.Change Oracle.Chart.Weyl
local instance choiceLiveAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

private theorem table_live_after_change {I Y k L : Type} [Fintype I] [DecidableEq I]
    [Field k] [Field L] {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (φ : k →+* L) (carrier : (∀ i,A i) ≃ Y) (entry : Y → k)
    (native : (∀ i,A i) → L) (c : Lˣ)
    (H Z : ∀ i,Matrix (A i) (A i) L) (inv : ∀ i,Z i * H i = 1)
    (read : ∀ z,φ (entry (carrier z)) = (c : L) * (Weyl.kron H *ᵥ native) z) :
    entry ≠ 0 ↔ native ≠ 0 := by
  constructor
  · intro live zero
    apply live
    funext y
    obtain ⟨z,rfl⟩ := carrier.surjective y
    apply φ.injective
    simp only [read,zero,Matrix.mulVec_zero,Pi.zero_apply,mul_zero,map_zero]
  · intro live zero
    have gone : Weyl.kron H *ᵥ native = 0 := by
      funext z
      apply (mul_eq_zero.mp ?_).resolve_left c.ne_zero
      rw [← read,zero,Pi.zero_apply,map_zero]
    have inverse : Weyl.kron Z * Weyl.kron H = 1 := by
      rw [Weyl.kron_mul]
      simp only [inv,Weyl.kron_one]
    have value := congrArg (fun z => Weyl.kron Z *ᵥ z) gone
    rw [Matrix.mulVec_mulVec,inverse,Matrix.one_mulVec,Matrix.mulVec_zero] at value
    exact live value

variable [∀ u,CharP (Ω u) (p u)] (square : (Fintype.card D)^2 < p x)

local notation "row₀" => (heads.choiceLocalRow x (choice x) (live x))
local notation "n₀" => ((model x).model)
local notation "f₀" => ((n₀).scan.r.updated (n₀).scan.adjusted (book x).original)
local notation "table₀" => ((S x).terminalSectorTable (algebraMap (K x) (J x))
  (fun c => joint.sectors.U ⟨x,c⟩) (fun c => joint.sectors.V ⟨x,c⟩) (choice x))

include square

theorem booked_site_live_iff (v : Fin (G x).vertices) :
    (table₀) v ≠ 0 ↔ (W).ketAt (f₀) v ((row₀) v) ≠ 0 := by
  let a := (row₀) v
  let native := fun z : Config ((W).Row v a) => Descent.reduce (n₀).place (n₀).actualPrimal v ((B).word v a z)
  let carrier := heads.siteCarrier joint choice live x v a rfl square
  obtain ⟨c,H,Z,_,inv,_,read⟩ := heads.siteGauge_exists joint x v a square
  have row : (table₀) v ≠ 0 ↔ native ≠ 0 :=
    table_live_after_change (θ x).toRingHom carrier ((table₀) v) native c H Z inv
      (fun z => (heads.siteCarrier_table joint choice live x v a rfl square z).trans (read z))
  refine row.trans ⟨?_,?_⟩
  · intro liveRow dead
    exact liveRow (funext ((book x).reduced_actualPrimal_zero_of_ket_zero v a dead))
  · intro liveRow zero
    obtain ⟨z,hz⟩ := (book x).occupied_native_nonzero v ⟨a,liveRow⟩
    exact hz (congrFun zero z)

theorem booked_choice_live_iff :
    Data.terminalChoiceLive joint.sectors choice x ↔
      ∀ v,(W).ketAt (f₀) v ((row₀) v) ≠ 0 := by
  rw [Data.terminalChoiceLive_iff_sectorTables]
  exact forall_congr' (fun v => heads.booked_site_live_iff joint book choice live x square v)

end Holant.Oracle.Modular.TerminalProjectors
