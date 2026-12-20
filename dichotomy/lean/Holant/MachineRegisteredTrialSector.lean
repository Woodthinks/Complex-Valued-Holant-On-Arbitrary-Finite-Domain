import Holant.ResidueTerminalPointEncoding
import Holant.ResidueTerminalRouteModels
import Holant.MachineRegisteredFaceIncidence
import Holant.ClassicalRouteWire

/-! Identification of a physical matrix sector with the encoded route
projector, in the playback chart of the actual incidence. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "W" => (model x).model.scan.Selection


omit [(x : X) → Fintype (J x)] in
theorem trial_point_sector (u : (W).Point) :
    ((model x).playback.frame (model x).gauge u.1).HoldsMatrixSector
      (model x).model.place (θ x).toRingHom ((W).pointSpace u)
      (Data.formalSlotProjector heads.routeTable x (heads.encodePoint x u).1 (heads.encodePoint x u).2) := by
  let formal : (W).Formal := ⟨u.1,u.2.2⟩
  let pin := Many.ends (G x)
  let head : Data.HeadRequest S := ⟨x,(pin formal.1).1⟩
  let rename := (model x).model.placement.viewed.rename formal.1
  let j : Cut.Used (heads.P head) := (heads.tag head).symm (rename.block u.2.1)
  let i := rename.axis formal.2
  have name : heads.routeBlockNames x formal u.2.1 = j.val := by
    change heads.blockNumber head (rename.block u.2.1) = j.val
    rw [← heads.blockNumber_tag head j]
    exact congrArg (heads.blockNumber head) ((heads.tag head).apply_symm_apply _).symm
  let m := model x
  let z : (W).Point := ⟨headAt pin head.2,heads.tag head j,i⟩
  have face : PortFace z u (pin u.1).2 :=
    portFace_head m.model.restart.aligned _ _ rfl
      (((heads.tag head).apply_symm_apply (rename.block u.2.1)).heq.trans (rename.on_block _))
      (rename.on_axis _)
  change (m.playback.frame m.gauge u.1).HoldsMatrixSector m.model.place (θ x).toRingHom
    ((W).pointSpace u) (oriented (pin u.1).2 (heads.guardedSlot
      ⟨x,(S x).formalWire (routeFormalEnd (model := model) x formal)⟩
      (heads.routeBlockNames x formal u.2.1) ((S x).formalSlot (routeFormalEnd (model := model) x formal))))
  erw [routeFormalEnd_wire,name,routeFormalEnd_slot,heads.guardedSlot_at,
    ← heads.supportedSlot_used head i j]
  cases side : (pin u.1).2
  · rw [side] at face
    change u = z at face
    rw [face]
    exact heads.supportedSlot_holds head i j
  · rw [side] at face
    obtain ⟨R,wire⟩ := face
    have loc : u.1 = m.model.restart.sites.σ z.1 := by
      apply pin.injective
      change pin u.1 = pin (Many.Local.other pin (headAt pin head.2))
      rw [Many.Local.apply_other,headAt,pin.apply_symm_apply]
      exact Prod.ext rfl side
    rw [wire.sector (fun _ => rfl),loc,m.playback.frame_paired]
    exact heads.supportedSlot_holds_opposite head i j

end Holant.Oracle.Modular.TerminalProjectors
