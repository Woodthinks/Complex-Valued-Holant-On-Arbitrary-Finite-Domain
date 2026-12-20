import Holant.ResidueTerminalPointEncoding
import Holant.ResidueTerminalPointBond
import Holant.ClassicalFlowPeer
import Holant.ChannelFlagWalkWire
import Holant.ClassicalRouteBondPoint

/-! Transport the two orientations of a physical wire to the single
formal-end flip used by the machine point graph. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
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
local notation "W" => (model x).model.scan.Selection

private theorem same_wire_name {C : Type} {L : C → Type} {B : Type}
    (name : ∀ c, L c → B) {u v : C} (wire : u = v)
    {a : L u} {b : L v} (same : HEq a b) : name u a = name v b := by
  subst v
  exact congrArg (name u) (eq_of_heq same)

omit [(x : X) → Fintype (J x)] in
theorem encodePoint_wire {u v : (W).Point} {R : Matrix (SpaceAt u) (SpaceAt v) ℂ}
    (wire : (W).Wire u v R) :
    heads.encodePoint x v = (formalFlip (heads.encodePoint x u).1,(heads.encodePoint x u).2) := by
  let pin := Many.ends (G x)
  let view := (model x).model.placement.viewed
  have sides := wire.ends (model x).model.restart.aligned
  have sameWire : (pin u.1).1 = (pin v.1).1 := (congrArg Prod.fst sides).symm
  have block : HEq ((view.rename u.1).block u.2.1) ((view.rename v.1).block v.2.1) :=
    ((view.rename u.1).on_block u.2.1).trans
      (wire.coordinates.1.trans ((view.rename v.1).on_block v.2.1).symm)
  have axis : HEq ((view.rename u.1).axis u.2.2) ((view.rename v.1).axis v.2.2) :=
    ((view.rename u.1).on_axis u.2.2).trans
      (wire.coordinates.2.trans ((view.rename v.1).on_axis v.2.2).symm)
  have blockName : heads.routeBlockNames x ⟨u.1,u.2.2⟩ u.2.1 =
      heads.routeBlockNames x ⟨v.1,v.2.2⟩ v.2.1 := by
    change heads.blockNumber ⟨x,(pin u.1).1⟩ ((view.rename u.1).block u.2.1) =
      heads.blockNumber ⟨x,(pin v.1).1⟩ ((view.rename v.1).block v.2.1)
    exact same_wire_name (fun c => heads.blockNumber ⟨x,c⟩) sameWire block
  have slotName : slotNumber (model := model) ⟨x,(pin u.1).1⟩ ((view.rename u.1).axis u.2.2) =
      slotNumber (model := model) ⟨x,(pin v.1).1⟩ ((view.rename v.1).axis v.2.2) := by
    exact same_wire_name (fun c => slotNumber (model := model) ⟨x,c⟩) sameWire axis
  have endName : routeFormalEnd (model := model) x ⟨v.1,v.2.2⟩ =
      formalFlip (routeFormalEnd (model := model) x ⟨u.1,u.2.2⟩) := by
    unfold routeFormalEnd formalFlip
    apply Prod.ext
    · apply congrArg finProdFinEquiv
      exact Prod.ext (congrArg (S x).wires.order sameWire.symm) slotName.symm
    · have hs := congrArg Prod.snd sides
      exact hs
  exact Prod.ext endName blockName.symm

omit [(x : X) → Fintype (J x)] in
theorem encodePoint_peer (u : (W).Point) :
    heads.encodePoint x ((W).peer u) =
      (formalFlip (heads.encodePoint x u).1,(heads.encodePoint x u).2) := by
  obtain ⟨R,wire⟩ := (W).to_peer u
  exact heads.encodePoint_wire x wire

omit [(x : X) → Fintype (J x)] in
theorem pointAcross_iff_wire
    (peerEncoding : ∀ u : (W).Point,
      heads.encodePoint x ((W).peer u) =
        (formalFlip (heads.encodePoint x u).1,(heads.encodePoint x u).2))
    (u v : (W).Point) :
    heads.pointAcross x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W).acrossEdge u v ∨ (W).acrossEdge v u := by
  constructor
  · intro h
    have equal : heads.encodePoint x v = heads.encodePoint x ((W).peer u) := by
      rw [peerEncoding]
      exact Prod.ext h.2.2.1 h.2.2.2
    have uv : v = (W).peer u := heads.encodePoint_injective x equal
    subst v
    obtain ⟨M,wire⟩ := (W).to_peer u
    exact wire.orient
  · intro h
    have wire : ∃ M,(W).Wire u v M := by
      rcases h with h|h
      · obtain ⟨t,a,rfl,rfl⟩ := h
        exact ⟨_,.forward t a⟩
      · obtain ⟨t,a,rfl,rfl⟩ := h
        exact ⟨_,.backward t a⟩
    obtain ⟨M,wire⟩ := wire
    have peer := peerEncoding u
    rw [wire.end_eq] at peer
    have hs := congrArg Prod.snd peer
    exact ⟨heads.encodePoint_present x u,heads.encodePoint_present x v,
      congrArg Prod.fst peer,hs⟩

omit [(x : X) → Fintype (J x)] in
theorem pointAcross_iff_actual (u v : (W).Point) :
    heads.pointAcross x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W).acrossEdge u v ∨ (W).acrossEdge v u :=
  heads.pointAcross_iff_wire x (heads.encodePoint_peer x) u v

omit [(x : X) → Fintype (J x)] in
theorem pointStep_iff_link
    {live bond : Data.TerminalAlphabet.VisitRequest
      (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D) → Prop}
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (localMatch : ∀ u v : (W).Point,
      heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔ (W).localBond f u v)
    (u v : (W).Point) :
    heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔ (W).link f u v := by
  change (heads.pointAcross x (heads.encodePoint x u) (heads.encodePoint x v) ∨
    heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v)) ↔ _
  rw [heads.pointAcross_iff_actual x,localMatch,(W).link_iff_localBond]
  exact or_assoc

end Holant.Oracle.Modular.TerminalProjectors
