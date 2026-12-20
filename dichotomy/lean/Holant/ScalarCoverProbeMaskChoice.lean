import Holant.ScalarCoverProbeMask
import Holant.ScalarCoverProbeVertex
import Holant.ResidueTerminalMaskFrame
import Holant.ResidueTerminalMaskBook
import Holant.ResidueTerminalChoiceMate

/-! Matching the mask projector with the word embedding of a
local choice. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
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


def probeCut (i : ports (G x) v) : Matrix D D (J x) :=
  probeMask (pin₀ ⟨v,i⟩).2 (heads.P ⟨x,(pin₀ ⟨v,i⟩).1⟩ (choice (pin₀ ⟨v,i⟩).1))

theorem probeCut_cover (z₁ : ports (G x) v → D) :
    z₁ ∈ Set.range ((B₀).word v row₀) ↔ ∀ i,masks₀ i (z₁ i) := by
  let p (i : ports (G x) v) := (pin₀ ⟨v,i⟩).1
  have eq (i : ports (G x) v) : heads.tag ⟨x,p i⟩ ⟨choice (p i),live (p i)⟩ =
      ((B₀).rename ⟨v,i⟩).block (row₀ i) := by
    have num : heads.localBlockEquiv x v i (row₀ i) = ⟨choice (p i),live (p i)⟩ :=
      Subtype.ext (heads.choiceLocalRow_number x choice live v i)
    exact (congrArg (heads.tag ⟨x,p i⟩) num.symm).trans ((heads.tag ⟨x,p i⟩).apply_symm_apply _)
  constructor
  · rintro ⟨a,rfl⟩ i
    change (model x).model.placement.plan.mask (p i)
      (heads.tag ⟨x,p i⟩ ⟨choice (p i),live (p i)⟩) _
    rw [eq]
    exact (B₀).word_in_mask v row₀ a i
  · intro known
    let u := (B₀).wordMaskEquiv v row₀
    have hit (i : ports (G x) v) :
        (model x).model.placement.plan.mask (p i) (((B₀).rename ⟨v,i⟩).block (row₀ i)) (z₁ i) := by
      rw [← eq]
      exact known i
    let z₂ := fun i => (⟨z₁ i,hit i⟩ : {j : D // (model x).model.placement.plan.mask (p i)
      (((B₀).rename ⟨v,i⟩).block (row₀ i)) j})
    refine ⟨u.symm z₂,funext fun i => ?_⟩
    exact congrArg Subtype.val (congrFun (u.apply_symm_apply z₂) i)

theorem probeCut_numeric :
    let U := BasisMap.product (fun i => (frames₀ i).numeric)
    let e₁ := (B₀).word v row₀
    (kron (heads.probeCut x choice v)).map (θ x).toRingHom =
      U.push (Controlled.inc (Ω x) e₁ * (Controlled.inc (Ω x) e₁)ᵀ) := by
  apply probeMask_product _ _ _ _ masks₀ (heads.probeCut_cover x choice live v)
  intro i
  have ord := (model x).playback.probe_frame_incidence (model x).gauge ⟨v,i⟩
  dsimp only
  erw [← ord]
  exact probeMask_side _ _ _ _ _ (heads.mask_numeric ⟨x,(pin₀ ⟨v,i⟩).1⟩ ⟨_,live (pin₀ ⟨v,i⟩).1⟩)

end Holant.Oracle.Modular.TerminalProjectors
