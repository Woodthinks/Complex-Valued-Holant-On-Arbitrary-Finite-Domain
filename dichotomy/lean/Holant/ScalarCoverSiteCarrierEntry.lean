import Holant.ScalarCoverPointSearch
import Holant.ScalarCoverSiteFrame

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x,Field (J x)] {e : Index J}
  {P : ∀ x,Fin b → Matrix D D (J x)} {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (J x)}
  (A : Aligned d enc e P Q)

theorem Aligned.carryPi_digit {U Y : Type} {Z : U → Type}
    (w : U → X) (j t : ∀ i,{a : Fin b // P (w i) a ≠ 0}) (same : ∀ i, j i = t i)
    (pack : Y ≃ ∀ i,Z i)
    (digit : ∀ i,Z i ≃ ShapeWord (A.selectedShape (w i) (j i).val (j i).property))
    (y : Y) (i : U) (u : I) :
    let source := pack.trans (Equiv.piCongrRight digit)
    let target := source.trans (A.carryPi w j t same)
    ((A.books (t i).val).letters ⟨w i,(t i).property⟩ (target y i) u).val =
      (digit i (pack y i) u).val :=
  A.carry_digit (w i) (j:=j i) (t:=t i) (same i) (digit i (pack y i)) u

end Holant.Oracle.Chart.JointFrame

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
local notation "digits" => (fun (word : Config ((W).Row v a)) i =>
  (joint.books (choice x ((axis) i))).letters ⟨⟨x,(axis) i⟩,live x ((axis) i)⟩ ((carried) word i))

set_option maxHeartbeats 400000 in
theorem siteCarrier_entry (word : Config ((W).Row v a)) (i : ports (G x) v) (u : Fin d) :
    ((digits) word i u).val =
      (heads.physicalPortDigits joint x v a i square ((grouped) word i) u).val :=
  joint.carryPi_digit (siteHead)
    (fun i => heads.localBlockEquiv x v i (a i))
    (fun i => ⟨choice x ((axis) i),live x ((axis) i)⟩)
    (fun i => heads.site_label choice live x v a row i)
    (grouped) (fun i => heads.physicalPortDigits joint x v a i square) word i u

end Holant.Oracle.Modular.TerminalProjectors
