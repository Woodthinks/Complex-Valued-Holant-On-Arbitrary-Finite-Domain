import Holant.MachineRegisteredPortProduct
import Holant.MachineRegisteredBookProbe
import Holant.ResidueTerminalChoiceMate

/-! Compress the guarded physical probe in the occupied sector.
The action at an omitted slot is the identity; the retained actions lie
in the Pauli lines furnished by the common history. -/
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


open Quadratic Quadratic.Follows Many.Local
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  {w : ℕ} (bound : Fintype.card D ≤ w)
  (q : heads.PointBlocks x) (u : heads.PointLines x) (v : Fin (G x).vertices)
local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "use₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)
local notation "row₀" => (heads.choiceLocalRow x pick₀ use₀ v)
local notation "op₀" => packetOperator (Many.ends (G x)) (heads.pointProduct x pop u) v


def probeSlots (i : (W).Positions v) : Channel.Op ((W).Row v row₀ i) :=
  heads.portAction x v i.1 (row₀ i.1) pop u i.2

theorem probeSlots_expansion (aligned : heads.siteAligned x bound q u v) :
    (op₀) = Channel.expand ((W).localChart v row₀) (kron (heads.probeSlots x pop bound q u v)) := by
  exact packetOperator_chart (Many.ends (G x)) (heads.pointProduct x pop u) v
    ((W).grids v) row₀ (heads.probeSlots x pop bound q u v) fun i =>
      heads.pointProduct_port x v i (row₀ i) pop u bound q
        (heads.choiceLocalRow_number x pick₀ use₀ v i).symm aligned

variable (f : ∀ v,(ports (G x) v → D) → ℂ)

theorem probeSlots_follows (hf : (W).Flat f)
    (same : ∀ a,(W).hit (phase₀) a ↔ (W).hit f a)
    (live : (W).ketAt f v row₀ ≠ 0) :
    Follows ((W).ketAt f v row₀) (dualOf ((W).ketAt f v row₀))
      (kron (heads.probeSlots x pop bound q u v)) := by
  obtain ⟨c,_,ready⟩ := hf.ready v
  let hr := ready row₀ live
  obtain ⟨z₀,hz⟩ := hr.anchor
  have away (i : (W).Positions v) (off : i ∉ (W).retainedAt f v row₀) :
      heads.probeSlots x pop bound q u v i = 1 :=
    heads.portAction_blank x v i.1 (row₀ i.1) pop u i.2
      (fun on => off (((W).retained_iff f v row₀ i).mpr ((same _).mp on)))
  refine (full_product_test (charts₀) (n₀).restart.valid hf.available v row₀
    hr.factors hz (heads.probeSlots x pop bound q u v) away ?_).1
  intro i
  have mark := ((W).keep_iff v row₀ i.val).mp
    ((W).contains f (n₀).restart.valid hf.available v row₀ i.property)
  have on := (same _).mpr (((W).retained_iff f v row₀ i.val).mp i.property)
  have admitted := (heads.portAction_held x v i.val.1 (row₀ i.val.1) pop u i.val.2 on mark).1
  exact Projective.onLine_fixed (siteBasis (charts₀) (n₀).restart.valid hf.available v row₀ i).T admitted

theorem pointSector_port (i : ports (G x) v) :
    faceAction (Many.ends (G x) ⟨v,i⟩).2
      (heads.pointSector x q (Many.ends (G x) ⟨v,i⟩).1) =
        ((W).item ⟨v,i⟩).E (row₀ i) :=
  heads.port_sector_face x v i (row₀ i) _ (heads.choiceLocalRow_number x pick₀ use₀ v i).symm

theorem pointSector_norm :
    packetExpectation (Many.ends (G x)) f (heads.pointSector x q) v =
      star ((W).ketAt f v row₀) ⬝ᵥ (W).ketAt f v row₀ :=
  packetExpectation_sector (Many.ends (G x)) f (heads.pointSector x q) v
    ((W).grids v) row₀ (heads.pointSector_port x bound q v)

theorem pointExpectation_slots (aligned : heads.siteAligned x bound q u v) :
    heads.pointExpectation x pop f q u v =
      dualOf ((W).ketAt f v row₀) ⬝ᵥ (kron (heads.probeSlots x pop bound q u v) *ᵥ
        (W).ketAt f v row₀) := by
  unfold pointExpectation
  rw [heads.pointSector_norm x bound q v f,dualOf_dot]
  exact congrArg (· / _) (packetExpectation_chart (Many.ends (G x)) f
    (heads.pointProduct x pop u) v ((W).grids v) row₀ (heads.probeSlots x pop bound q u v)
      (heads.probeSlots_expansion x pop bound q u v aligned))

end Holant.Oracle.Modular.TerminalProjectors
