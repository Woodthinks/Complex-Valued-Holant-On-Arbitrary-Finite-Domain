import Holant.ScalarCoverPointSearch
import Holant.ScalarCoverSiteFrame

/-! Record the observable action of the same gauges that change the
terminal tensor, at every slot of every occupied incident port. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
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

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (v : Fin (G x).vertices)



open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Pauli.Slot.Array Change
variable [∀ u,CharP (Ω u) (p u)] (a : ((model x).model.scan.Selection).LabelsAt v) (square : (Fintype.card D)^2 < p x)
local notation "row₀" => ((W).Row v a)
local notation "matrices₀" => (∀ i : (W).Positions v,Matrix ((row₀) i) ((row₀) i) (Ω x))
local notation "liveU" => (fun i => heads.physicalPortSearchedU joint x v a i square)
local notation "liveV" => (fun i => heads.physicalPortSearchedV joint x v a i square)
local notation "maskU" => (heads.physicalPortMaskU x v a)
local notation "maskV" => (heads.physicalPortMaskV x v a)

/-- Both directions of the embedding commute with the slot change.
At a dual incidence the paired transpose determines the slot change. -/
def siteSlotRead (H L : (matrices₀)) : Prop :=
  ∀ i : ports (G x) v,∀ t : ((W).item ⟨v,i⟩).L.I,
    let U := if dual (pin) v i then (L ⟨i,t⟩)ᵀ else H ⟨i,t⟩
    let V := if dual (pin) v i then (H ⟨i,t⟩)ᵀ else L ⟨i,t⟩
    stack ((liveU) i) ((liveV) i) * slotEmbedding (K:=Ω x) (A:=((W).item ⟨v,i⟩).L.T (a i)) t =
      (stack ((maskU) i) ((maskV) i) * slotEmbedding (K:=Ω x) (A:=((W).item ⟨v,i⟩).L.T (a i)) t) *
        stack V U ∧
    slotReadback (K:=Ω x) (A:=((W).item ⟨v,i⟩).L.T (a i)) t * stack ((liveV) i) ((liveU) i) =
      stack U V * (slotReadback (K:=Ω x) (A:=((W).item ⟨v,i⟩).L.T (a i)) t * stack ((maskV) i) ((maskU) i))

omit [∀ x,Fintype (J x)] in
theorem siteGauge_exists :
    ∃ (c : (Ω x)ˣ) (H L : (matrices₀)),
      (∀ i,H i * L i = 1) ∧ (∀ i,L i * H i = 1) ∧
      heads.siteSlotRead joint x v a square H L ∧
      ∀ word : Config (row₀),
        portCompress (fun i => dual (pin) v i) (liveU) (liveV)
          (algebraMap (K x) (Ω x) ∘ (S x).table v) (group ((W).grids v) a word) =
          (c : Ω x) * (kron H *ᵥ (fun y => Descent.reduce (model x).model.place
            (model x).model.actualPrimal v ((B).word v a y))) word := by
  obtain ⟨c,H,L,hc,hl,lh,value,_,X,Z,_,_,_,_,_,slot,left,right⟩ :=
    heads.physical_row_product_gauge joint x v a square
  refine ⟨Units.mk0 c hc,H,L,hl,lh,?_,fun y => congrFun value y⟩
  intro i t
  have u : (if dual (pin) v i then (L ⟨i,t⟩)ᵀ else H ⟨i,t⟩) = X i t := by
    rw [left i t,right i t]
    cases dual (pin) v i <;> rfl
  have w : (if dual (pin) v i then (H ⟨i,t⟩)ᵀ else L ⟨i,t⟩) = Z i t := by
    rw [left i t,right i t]
    cases dual (pin) v i <;> rfl
  dsimp only
  rw [u,w]
  exact slot i t

end Holant.Oracle.Modular.TerminalProjectors
