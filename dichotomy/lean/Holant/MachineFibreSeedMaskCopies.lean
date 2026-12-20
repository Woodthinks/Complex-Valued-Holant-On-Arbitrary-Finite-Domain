import Holant.MachineFibreSeedMaskLine

/-! A numerical realization for each physical line covers every ordered
point index, even when the two line enumerations differ. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "pin" => (Many.ends (G x))

open Oracle.Transfer Pauli.Sites.Selection.Plan.Viewed


open Pauli.Route
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "n₀" => (model x).model
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
local notation "φ₀" => (θ x).toRingHom
local notation "actual₀" => (fun u : (W).Point => (model x).playback.frame (model x).gauge u.1)

omit [∀ x,Fintype (J x)] [∀ x,CharP (J x) (p x)] in
theorem pointLabelsExist_of_mask (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : (W).Positions v) (active : (W).hit phase₀ ((W).point v a i))
    (small : d < p x)
    (copies : ∀ P : Relay.Label ((W).Row v a i) ℂ,Pauli.Sites.Selection.Lines charts₀ ((W).point v a i) P →
      let F₀ := (rowFrame (n₀).placement.slots v a i).val
      let side := (pin ⟨v,i.1⟩).2
      let s := (heads.physicalPortMaskRouteSlot x v a i.1 i.2 small).oriented side
      ∃ (R : Relay.Label ((W).Row v a i) (Ω x)) (M₀ : Relay.Label D (J x)),
        Along (n₀).place (between F₀ F₀ᴴ * P * between F₀ᴴ F₀) R ∧
        s.U * R * s.V = (lineSide side M₀).map φ₀) :
    heads.pointLabelsExist x (heads.encodePoint x ((W).point v a i)) := by
  intro nz j
  let u := (W).point v a i
  let F₀ := rowFrame (n₀).placement.slots v a i
  let side := (pin ⟨v,i.1⟩).2
  let s := (heads.physicalPortMaskRouteSlot x v a i.1 i.2 small).oriented side
  have all := heads.lineList_physical x u active
  obtain ⟨_,⟨P,line,rfl⟩,matchLine⟩ := all.1 j
  obtain ⟨R,M₀,r,eq⟩ := copies P line
  have read := heads.physical_slot_read x v a i.1 i.2 small
  have result := lineFrame_raw_slot (φ := φ₀) u s ((actual₀) u).routeSpin F₀.val
    (Channel.rot_left F₀) read P (lineSide side M₀)
  have sideEq : (heads.encodePoint x u).1.2 = side := rfl
  have pass := matchLine M₀
  rw [sideEq] at pass
  obtain ⟨_,holds⟩ := pass.mpr (result.mpr ⟨R,r,eq⟩)
  exact ⟨M₀,holds⟩

end Holant.Oracle.Modular.TerminalProjectors
