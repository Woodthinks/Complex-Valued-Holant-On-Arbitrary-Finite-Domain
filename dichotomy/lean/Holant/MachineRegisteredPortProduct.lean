import Holant.MachineRegisteredPortAction
import Holant.MachineRegisteredPointExpectation
import Holant.ClassicalPacketExpectation

/-! The product over actual head slots and padding is the expansion
of the tensor of the oriented local slot actions. -/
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
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)


variable (x : X) (v : Fin (G x).vertices) (i : ports (G x) v)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "place₀" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "rename₀" => ((B).rename ⟨v,i⟩)
local notation "source₀" => ((W).item ⟨v,i⟩)
local notation "target₀" => ((terminalHead model (place₀)).U)
variable (j : ((model x).model.scan.Selection.item ⟨v,i⟩).J)
local notation "tag₀" => (heads.tag (place₀) (heads.localBlockEquiv x v i j))

local notation "n₀" => (model x).model
local notation "edge₀" => (Many.ends (G x) ⟨v,i⟩).1
local notation "side₀" => (Many.ends (G x) ⟨v,i⟩).2
local notation "port₀" => heads.localBlockEquiv x v i j
local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
  (t : ((model x).model.scan.Selection.item ⟨v,i⟩).L.I)
local notation "axis₀" => (rename₀).axis t
local notation "num₀" => slotNumber (model:=model) (place₀) (axis₀)
local notation "label₀" => (heads.axisLabel x pop u (edge₀,num₀) (port₀).val)
local notation "global₀" => (⟨headAt (Many.ends (G x)) (edge₀),(tag₀),axis₀⟩ : (W).Point)
local notation "local₀" => (⟨⟨v,i⟩,j,t⟩ : (W).Point)

open Many.Local Data.TerminalLineAlphabet

local notation "name₀" => (fun k => heads.pointNameEquiv x pop (edge₀,k) (u (edge₀,k)))
local notation "slots₀" => ((rename₀).axis.toEmbedding.trans (heads.numberedSlots (place₀)))

theorem port_sector_face (a : Fin (Data.TerminalAlphabet.labels heads.P (place₀)).length)
    (lbl : Data.TerminalAlphabet.select heads.P (place₀) a = (port₀).val) :
    faceAction (side₀) ((target₀).E (heads.selectedTag (place₀) a)) = (source₀).E j := by
  have eq : heads.selectedTag (place₀) a = (tag₀) :=
    congrArg (heads.tag (place₀)) (Subtype.ext lbl)
  rw [eq]
  exact head_sector_face («W» := W) (n₀).restart.aligned (fun _ => rfl) ⟨v,i⟩ j (tag₀)
    ((heads.portTag_eq x v i j).heq.trans ((rename₀).on_block j))

theorem pointAction_pad (k : Fin d) (miss : k ∉ Set.range slots₀) :
    heads.pointAction x (edge₀,k) (name₀ k) =
      (target₀).E (heads.selectedTag (place₀) (name₀ k).1) := by
  have off : ¬ heads.PointMarked (place₀) k (Data.TerminalAlphabet.select heads.P (place₀) (name₀ k).1) := by
    rintro ⟨_,a,h,_⟩
    obtain ⟨i',rfl⟩ := (rename₀).axis.surjective a
    exact miss ⟨i',h⟩
  unfold pointAction
  exact dite_eq_right off

theorem pointAction_port
    (lbl : Data.TerminalAlphabet.select heads.P (place₀) (name₀ num₀).1 = (port₀).val) :
    faceAction (side₀) (heads.pointAction x (edge₀,num₀) (name₀ num₀)) =
      Slot.action ((source₀).L.position t j) (heads.portAction x v i j pop u t) := by
  refine Eq.trans ?_ (heads.portAction_facing x v i j pop u t).symm
  refine congrArg (faceAction (side₀)) ?_
  refine (heads.pointAction_axis x (edge₀) (port₀) (axis₀) (name₀ num₀) lbl).trans ?_
  exact congrArg (fun s => slotAction (global₀)
    (heads.axisAction x (edge₀) (port₀) (axis₀) s))
    (heads.axisLabel_eq x pop u (edge₀,num₀) (port₀).val lbl).symm

theorem pointProduct_port {w : ℕ} (bound : d ≤ w) (q : heads.PointBlocks x)
    (huse : Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩ (edge₀) = (port₀).val)
    (aligned : heads.siteAligned x bound q u v) :
    faceAction (side₀) (heads.pointProduct x pop u (edge₀)) =
      Channel.expand ((source₀).L.V j) (kron (heads.portAction x v i j pop u)) := by
  have key (k : Fin d) : Data.TerminalAlphabet.select heads.P (place₀) (name₀ k).1 = (port₀).val :=
    (congrArg (Data.TerminalAlphabet.select heads.P (place₀))
      (heads.axisLabel_sector x pop u (edge₀,k) bound q (aligned i k))).trans huse
  unfold pointProduct
  rw [← faceAction_prod]
  refine (source₀).L.position_product j slots₀ (heads.portAction x v i j pop u)
    (fun k => faceAction (side₀) (heads.pointAction x (edge₀,k) (name₀ k)))
    (fun t => heads.pointAction_port x v i j pop u t (key _)) ?_ _
    (fun k => List.mem_finRange k) (List.nodup_finRange _) ?_
  · intro k miss
    rw [heads.pointAction_pad x v i pop u k miss]
    exact heads.port_sector_face x v i j _ (key k)
  · intro eq
    have h := congrArg List.length eq
    simp [Fintype.card_ne_zero] at h

end Holant.Oracle.Modular.TerminalProjectors
