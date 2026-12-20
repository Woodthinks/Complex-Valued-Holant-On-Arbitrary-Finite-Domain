import Holant.ScalarCoverSiteCarrierEntry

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
local notation "digits" => (fun (word : Config ((W).Row v a)) i =>
  (joint.books (choice x ((axis) i))).letters ⟨⟨x,(axis) i⟩,live x ((axis) i)⟩ ((carried) word i))

local notation "numberAt" => (fun (i : ports (G x) v) =>
  (((B).rename ⟨v,i⟩).axis.toEmbedding.trans (heads.numberedSlots ((siteHead) i))))

set_option maxHeartbeats 150000 in
theorem siteCarrier_digit (word : Config ((W).Row v a)) (t : (W).Positions v) :
    ((digits) word t.1 ((S x).formalSlot (siteEnd (model:=model) x v t))).val =
      ((atSlot) t (word t)).val :=
  let number := (numberAt) t.1 t.2
  let eq : (S x).formalSlot (siteEnd (model:=model) x v t) = number :=
    routeFormalEnd_slot (model:=model) x ⟨⟨v,t.1⟩,t.2⟩
  (congrArg (fun i => ((digits) word t.1 i).val) eq).trans
    ((heads.siteCarrier_entry joint choice live x v a row square word t.1 number).trans
      (congrArg Fin.val (heads.pointLetter_coordinates joint x v a t.1 square ((grouped) word t.1) t.2)))

end Holant.Oracle.Modular.TerminalProjectors
