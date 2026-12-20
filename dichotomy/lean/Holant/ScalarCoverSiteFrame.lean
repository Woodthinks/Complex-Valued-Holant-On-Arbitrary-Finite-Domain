import Holant.ScalarCoverPortTransfer
import Holant.ScalarCoverSiteLabel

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
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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



open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array Pauli.Change
variable [∀ u,CharP (Ω u) (p u)] (a : ((model x).model.scan.Selection).LabelsAt v)
  (row : a = heads.choiceLocalRow x (choice x) (live x) v)
  (square : (Fintype.card D)^2 < p x)

local notation "siteHead" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v)
local notation "axis" => (fun i => edge (pin) v i)
local notation "carrier" => (fun i => Data.sectorCoordinate joint.sectors x ((axis) i) (choice x ((axis) i)))
local notation "grouped" => (group ((W).grids v) a)
local notation "atSlot" => (fun (t : (W).Positions v) =>
  (heads.pointLetter joint x v a t.1 square t.2))

local notation "carried" => (heads.siteCarrier joint choice live x v a row square)
theorem siteCarrier_left (word : Config ((W).Row v a)) (i : ports (G x) v) (t : D) :
    θ x (joint.sectors.U ⟨x,(axis) i⟩ (choice x ((axis) i)) t ((carried) word i)) =
      heads.physicalPortSearchedU joint x v a i square t ((grouped) word i) :=
  congrArg (θ x) (joint.carry_left ((siteHead) i)
    (j:=heads.localBlockEquiv x v i (a i)) (t:=⟨choice x ((axis) i),live x ((axis) i)⟩)
    (heads.site_label choice live x v a row i)
    (heads.physicalPortDigits joint x v a i square ((grouped) word i)) t)

theorem siteCarrier_right (word : Config ((W).Row v a)) (i : ports (G x) v) (t : D) :
    θ x (joint.sectors.V ⟨x,(axis) i⟩ (choice x ((axis) i)) ((carried) word i) t) =
      heads.physicalPortSearchedV joint x v a i square ((grouped) word i) t :=
  congrArg (θ x) (joint.carry_right ((siteHead) i)
    (j:=heads.localBlockEquiv x v i (a i)) (t:=⟨choice x ((axis) i),live x ((axis) i)⟩)
    (heads.site_label choice live x v a row i)
    (heads.physicalPortDigits joint x v a i square ((grouped) word i)) t)

open Oracle.Chart.Weyl

theorem siteCarrier_table (word : Config ((W).Row v a)) :
    θ x ((S x).terminalSectorTable (algebraMap (K x) (J x))
      (fun c => joint.sectors.U ⟨x,c⟩) (fun c => joint.sectors.V ⟨x,c⟩) (choice x) v ((carried) word)) =
      portCompress (fun i => dual (pin) v i)
        (fun i => heads.physicalPortSearchedU joint x v a i square)
        (fun i => heads.physicalPortSearchedV joint x v a i square)
        (algebraMap (K x) (Ω x) ∘ (S x).table v) ((grouped) word) :=
  portCompress_transfer (θ x) (fun i => dual (pin) v i)
    (A:=carrier) («B»:=fun i => Config (((W).item ⟨v,i⟩).L.T (a i)))
    (fun i => joint.sectors.U ⟨x,(axis) i⟩ (choice x ((axis) i)))
    (fun i => joint.sectors.V ⟨x,(axis) i⟩ (choice x ((axis) i)))
    (fun i => heads.physicalPortSearchedU joint x v a i square)
    (fun i => heads.physicalPortSearchedV joint x v a i square)
    ((S x).table v) ((carried) word) ((grouped) word)
    (heads.siteCarrier_left joint choice live x v a row square word)
    (heads.siteCarrier_right joint choice live x v a row square word)

end Holant.Oracle.Modular.TerminalProjectors
