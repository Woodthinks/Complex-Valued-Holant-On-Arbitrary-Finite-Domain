import Holant.MachineTerminalMaskFrame
import Holant.ResidueTerminalScalar

/-! Playback exposes every real terminal sector as a 0/1 mask, giving
an explicit same-place integral frame. -/
set_option autoImplicit false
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
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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

def sectorMask (w : Head) (j : Cut.Used (heads.P w)) : D → Prop :=
  (model w.1).model.placement.plan.mask w.2 (heads.tag w j)

omit [(x : X) → Fintype (J x)] in
theorem mask_source (w : Head) (j : Cut.Used (heads.P w)) :
    Controlled.conj (terminalFrame model w).source.g
      ((terminalHead model w).U.E (heads.tag w j)) =
      Matrix.diagonal (fun i => if heads.sectorMask w j i then 1 else 0) := by
  exact (model w.1).playback.sector_mask w.2 (heads.tag w j)

omit [(x : X) → Fintype (J x)] in
theorem mask_numeric (w : Head) (j : Cut.Used (heads.P w)) :
    (heads.P w j.val).map (θ w.1).toRingHom =
      (terminalFrame model w).numeric.push
        (Matrix.diagonal (fun i => if heads.sectorMask w j i then 1 else 0)) := by
  obtain ⟨B,along,eq⟩ := heads.scalar w j
  rw [heads.mask_source w j] at along
  let ν := (model w.1).model.place
  let mask := heads.sectorMask w j
  let Z : Matrix D D ν.A := Matrix.diagonal (fun i => if mask i then 1 else 0)
  have standard : Along ν (Matrix.diagonal (fun i => if mask i then 1 else 0))
      (Matrix.diagonal (fun i => if mask i then 1 else 0)) := by
    refine ⟨Z,?_,?_⟩ <;> ext i j <;> by_cases h : i = j <;> by_cases a : mask j <;>
      simp [Z,h,a]
  rw [eq,Images.same_value along standard]

omit [(x : X) → Fintype (J x)] in
theorem mask_frames (w : Head) (j : Cut.Used (heads.P w)) :
    let ν := (model w.1).model.place
    let mask := heads.sectorMask w j
    let U := maskFrameU ν mask
    let V := maskFrameV ν mask
    U * V = Matrix.diagonal (fun i => if mask i then 1 else 0) ∧ V * U = 1 ∧
    Along ν (U.map ν.A.subtype) (U.map ν.reduce) ∧
    Along ν (V.map ν.A.subtype) (V.map ν.reduce) := by
  exact ⟨maskFrame_project _ _,maskFrame_inverse _ _,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩

end Holant.Oracle.Modular.TerminalProjectors
