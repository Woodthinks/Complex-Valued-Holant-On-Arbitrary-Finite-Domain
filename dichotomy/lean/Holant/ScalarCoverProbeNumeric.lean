import Holant.ScalarCoverProbeMaskChoice
import Holant.ScalarCoverProbeFrame
import Holant.ResidueTerminalPrimal
import Holant.ClassicalPacketExpectation

/-! A single pair of numerical vectors suffices to test every
occupied sector. Both products are taken in physical port order. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Descent Many.Restart Pauli
open Channel.Filtration.Physical
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)


open Oracle.Chart.Weyl Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
variable (x : X) (choice : (terminalData T G ρ e i₀ z x).C → Fin (Fintype.card D))
  (live : ∀ c,heads.P ⟨x,c⟩ (choice c) ≠ 0) (v : Fin (G x).vertices)

local notation "pin₀" => (Many.ends (G x))
local notation "B₀" => (model x).model.placement.viewed
local notation "row₀" => (heads.choiceLocalRow x choice live v)
local notation "frames₀" => (fun i : ports (G x) v =>
  (model x).playback.frame (model x).gauge ⟨v,i⟩)
local notation "masks₀" => (fun i : ports (G x) v =>
  heads.sectorMask ⟨x,(pin₀ ⟨v,i⟩).1⟩ ⟨choice (pin₀ ⟨v,i⟩).1,live (pin₀ ⟨v,i⟩).1⟩)



open Channel.Filtration.ReplayOp Channel.Filtration.Controlled Descent
  Many.Local Oracle.Chart.JointFrame
local notation "B₁" => (BasisMap.product (fun i => (frames₀ i).numeric))
local notation "n₁" => ((model x).model)
local notation "ket₁" => (Descent.reduce (n₁).place (n₁).actualPrimal v)
local notation "word₁" => ((B₀).word v row₀)

def probeInput : (ports (G x) v → D) → J x :=
  algebraMap (K x) (J x) ∘ (S x).table v

def probeTest (R : ports (G x) v → Matrix D D (J x)) : Prop :=
  let x₀ := kron (heads.probeCut x choice v) *ᵥ
    probeInput (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (J:=J) (G:=G) x v
  ProbeRay x₀ (kron R *ᵥ x₀)

theorem probeInput_numeric :
    (θ x).toRingHom ∘ probeInput (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (J:=J) (G:=G) x v =
      (model x).scale v • ((B₁).u *ᵥ ket₁) := by
  refine Eq.trans ?_ ((model x).native_input v)
  exact funext fun y => (θ x).commutes ((S x).table v y)

variable (R : ports (G x) v → Matrix D D (J x)) (O : Fin (G x).edges → Channel.Op D)

def ProbesAt : Prop :=
  ∀ i : ports (G x) v, ProbeLift (n₁).place (θ x).toRingHom
    (probeFrame (pin₀ ⟨v,i⟩).2 (terminalFrame model ⟨x,(pin₀ ⟨v,i⟩).1⟩))
    (faceAction (pin₀ ⟨v,i⟩).2 (O (pin₀ ⟨v,i⟩).1)) (R i)

local notation "G₁" => (Spin.M (model x).playback.U v)
local notation "op₁" => (packetOperator (pin₀) O v)

theorem probe_vertex (lifts : ProbesAt (model:=model) (θ:=θ) x v R O) :
    let P := inc (Ω x) word₁ * (inc (Ω x) word₁)ᵀ
    let y := P *ᵥ ket₁
    let ν := (n₁).place
    ∃ U V : Matrix (ports (G x) v → D) (ports (G x) v → D) ν.A, ∃ c : ℂˣ,
      U.map ν.A.subtype = c.val • ((G₁) * (op₁) * (G₁)ᴴ) ∧
      V.map ν.A.subtype = c.inv • ((G₁) * (op₁)ᴴ * (G₁)ᴴ) ∧
      (heads.probeTest x choice v R ↔ ProbeRay y (U.map ν.reduce *ᵥ y)) := by
  let A := fun i : ports (G x) v => faceAction (pin₀ ⟨v,i⟩).2 (O (pin₀ ⟨v,i⟩).1)
  have lift (i : ports (G x) v) :
      ProbeLift (n₁).place (θ x).toRingHom (frames₀ i) (A i) (R i) := by
    have h := lifts i
    have eq := (model x).playback.probe_frame_incidence (model x).gauge ⟨v,i⟩
    change ProbeLift (n₁).place (θ x).toRingHom
      ((model x).playback.frame (model x).gauge ⟨v,i⟩) (A i) (R i)
    rw [← eq]
    exact h
  obtain ⟨U,V,c,b,forward,back,read⟩ :=
    ProbeLift.vertex frames₀ A R (fun _ => rfl) lift
  exact ⟨U,V,c,forward,back,ProbeRay.filtered word₁ (θ x).toRingHom (B₁) _ _ _
    _ _ _ b.val ((model x).scaleLive v) b.ne_zero
    (heads.probeCut_numeric x choice live v) read (probeInput_numeric (model:=model) (θ:=θ) x v)⟩

end Holant.Oracle.Modular.TerminalProjectors
