import Holant.ClassicalPacketAction
import Holant.MachineRegisteredAxisAction
import Holant.MachineRegisteredAxisLabel
import Holant.MachineRegisteredPointExpectation

/-! A sector-selected line acts in the orthogonal sum block indexed
by that same sector. The physical action is the tensor product of
the occupied Pauli axes and identities on the remaining slots. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

variable (x : X) (c : (terminalData T G ρ e i₀ z x).C)
  (j : Cut.Used (heads.P ⟨x,c⟩)) (i : (terminalHead model ⟨x,c⟩).U.L.I)

local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "grid₀" => (terminalHead model ⟨x,c⟩).U
local notation "tag₀" => heads.tag ⟨x,c⟩ j
local notation "num₀" => slotNumber (model:=model) ⟨x,c⟩ i
local notation "head₀" => headAt (Many.ends (G x)) c
local notation "point₀" => (⟨(head₀),(tag₀),i⟩ : (W).Point)
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts



open Channel Pauli.Change
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
local notation "name₀" => (fun t => heads.pointNameEquiv x pop (c,t) (u (c,t)))
local notation "slots₀" => heads.numberedSlots ⟨x,c⟩

def headAction : Channel.Op ((grid₀).L.T (tag₀) i) :=
  heads.axisAction x c j i (heads.axisLabel x pop u (c,num₀) j.val)

theorem headAction_unit :
    (heads.headAction x c j i pop u)ᴴ * heads.headAction x c j i pop u = 1 := by
  unfold headAction
  by_cases h : (W).hit (phase₀) (point₀)
  · have mark := hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) (point₀) h
    rw [heads.axisAction_active x c j i _ h mark]
    exact ((n₀).placement.packet (point₀) mark).T.unit _
  · rw [heads.axisAction_blank x c j i _ h,Matrix.conjTranspose_one,Matrix.one_mul]

theorem headAction_pair :
    (heads.headAction x c j i pop u)ᵀ * (heads.headAction x c j i pop u).map star = 1 := by
  have h := congrArg (fun a => Matrix.map a (starRingEnd ℂ))
    (heads.headAction_unit x c j i pop u)
  rw [Matrix.map_mul,Matrix.map_one] at h
  have eq : ((heads.headAction x c j i pop u)ᴴ).map (starRingEnd ℂ) =
      (heads.headAction x c j i pop u)ᵀ := by
    ext i j
    exact star_star _
  rw [eq] at h
  exact h
  · exact map_zero _
  · exact map_one _

variable {w : ℕ} (bound : Fintype.card D ≤ w) (q : heads.PointBlocks x)

set_option maxHeartbeats 1700000 in
theorem pointProduct_head
    (sector : Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩ c = j.val)
    (aligned : heads.pointAligned x bound q u) :
    heads.pointProduct x pop u c =
      Channel.expand ((grid₀).L.V (tag₀)) (kron (fun i => heads.headAction x c j i pop u)) := by
  have key (t : Fin d) : Data.TerminalAlphabet.select heads.P ⟨x,c⟩ (name₀ t).1 = j.val :=
    (congrArg (Data.TerminalAlphabet.select heads.P ⟨x,c⟩)
      (heads.axisLabel_sector x pop u (c,t) bound q (aligned (c,t)))).trans sector
  unfold pointProduct
  refine (grid₀).L.position_product (tag₀) (slots₀) (fun i => heads.headAction x c j i pop u)
    (fun t => heads.pointAction x (c,t) (name₀ t)) ?_ ?_ _
    (fun k => List.mem_finRange k) (List.nodup_finRange _) ?_
  · intro a
    let k := slotNumber (model:=model) ⟨x,c⟩ a
    have act := heads.pointAction_axis x c j a (name₀ k) (key k)
    unfold headAction
    erw [heads.axisLabel_eq x pop u (c,k) j.val (key k)]
    exact act
  · intro t miss
    have off : ¬ heads.PointMarked ⟨x,c⟩ t (Data.TerminalAlphabet.select heads.P ⟨x,c⟩ (name₀ t).1) := by
      rintro ⟨_,a,h,_⟩
      exact miss ⟨a,h⟩
    have eq : heads.selectedTag ⟨x,c⟩ (name₀ t).1 = (tag₀) :=
      congrArg (heads.tag ⟨x,c⟩) (Subtype.ext (key t))
    unfold pointAction
    rw [dite_eq_right off,eq]
  · intro empty
    have h := congrArg List.length empty
    simp [Fintype.card_ne_zero] at h

theorem headAction_order (line : heads.PointOrder x)
    (sector : Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩ c = j.val)
    (aligned : heads.pointAligned x bound q u) :
    heads.headAction x c j i pop (heads.permuteRow x pop line u) =
      heads.axisAction x c j i
        (line c (num₀) j.val (heads.axisLabel x pop u (c,num₀) j.val)) := by
  have key : Data.TerminalAlphabet.select heads.P ⟨x,c⟩ (name₀ num₀).1 = j.val :=
    (congrArg (Data.TerminalAlphabet.select heads.P ⟨x,c⟩)
      (heads.axisLabel_sector x pop u (c,num₀) bound q (aligned (c,num₀)))).trans sector
  exact congrArg (heads.axisAction x c j i) (heads.axisLabel_permute x pop u (c,num₀) _ line key)

end Holant.Oracle.Modular.TerminalProjectors
