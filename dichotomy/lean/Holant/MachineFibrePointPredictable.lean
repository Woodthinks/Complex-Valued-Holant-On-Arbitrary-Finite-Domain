import Holant.MachineFibrePointGuide
import Holant.MachineFibreGuideHistory
import Holant.ResidueTerminalPointWire
import Holant.ChannelFlagEmpiricalPeriod

/-! Relabel physical histories by the actual numerical point names.
The start condition used by the cycle enumeration is just the
existence of a successor. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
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
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable (live bond : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)


local notation "station" => (fun x => Station ((S x).formalSize d) d)


variable (x : X) (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
  (pair : ∀ u v : (model x).model.scan.Selection.Point,
    heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
    (model x).model.scan.Selection.localBond f u v)

local notation "W" => (model x).model.scan.Selection

omit [(x : X) → Fintype (J x)] in
include pair in
theorem point_rule_physical :
    heads.pointRule live bond x = (W).physicalRule f (heads.encodePoint x) := by
  funext s t
  apply propext
  constructor
  · intro h
    obtain ⟨u,hu⟩ := heads.encodePoint_onto_present x s h.1
    obtain ⟨v,hv⟩ := heads.encodePoint_onto_present x (Data.formalFlip t.1,t.2) h.2.1
    refine ⟨u,v,(pair u v).mp ?_,hu,?_⟩
    · rw [hu,hv]
      exact h
    · rw [heads.encodePoint_peer,hv]
      exact Prod.ext (Pairing.flip_flip t.1) rfl
  · rintro ⟨u,v,h,rfl,rfl⟩
    unfold pointRule
    rw [heads.encodePoint_peer]
    change heads.pointLocalBond live bond x (heads.encodePoint x u)
      (Pairing.flip (Pairing.flip (heads.encodePoint x v).1),(heads.encodePoint x v).2)
    rw [Pairing.flip_flip]
    exact (pair u v).mpr h

omit [(x : X) → Fintype (J x)] in
include pair in
theorem point_predictable
    (flat : (W).Flat f)
    (support : ∀ p,Channel.SupportOf (Pauli.marginal (ports (G x)) (fun _ => D) f p)
      ((model x).model.restart.sites.active p)) :
    Guide.Predictable (heads.pointRule live bond x) (fun s => ∃ t,heads.pointRule live bond x s t) := by
  rw [heads.point_rule_physical live bond x f pair]
  refine Pauli.Sites.Selection.physical_predictable (model x).model.restart.valid flat
    (fun _ => rfl) support (heads.encodePoint_injective x) ?_ ?_
  · intro u v
    exact (routeFormalEnd_injective (model := model) x).eq_iff
  · intro u v
    rw [heads.encodePoint_peer,heads.encodePoint_peer]
    exact ⟨fun h => (Pairing.flip_flip _).symm.trans
      ((congrArg Pairing.flip h).trans (Pairing.flip_flip _)),congrArg Pairing.flip⟩

end Holant.Oracle.Modular.TerminalProjectors
