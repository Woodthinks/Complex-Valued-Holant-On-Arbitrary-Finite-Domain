import Holant.ResidueTerminalProjectors
import Holant.PackedTerminalSectors
import Holant.MachineTerminalBlockProduction

/-! The recovered terminal sectors sum to the original closed input.
The active projector in this equality is the one computed at bootstrap. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular
open Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent Matrix Channel
open Many.Restart Pauli Pauli.Sites.Scan EmpiricalScan.NormalModel.Playback
open Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x, EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
  (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}

theorem TerminalScan.active_at_head
    (scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model) (x : X)
    (v : (S x).W) (i : (S x).I v) :
    Images.Range (Physical.localFlatten (S x).table v i)
      (if Physical.dual (S x).pin v i then (scan.active x (Physical.edge (S x).pin v i,false))ᵀ
        else scan.active x (Physical.edge (S x).pin v i,false)) := by
  let w := Physical.edge (S x).pin v i
  have hd : (S x).pin ⟨v,i⟩ = (w,Physical.dual (S x).pin v i) := rfl
  by_cases side : Physical.dual (S x).pin v i = true
  · have he : (S x).pin.symm (w,true) = ⟨v,i⟩ := by
      apply (S x).pin.injective
      rw [Equiv.apply_symm_apply,hd,side]
    have h := (scan.active_range x (w,false)).2
    change Images.Range (Physical.localFlatten (S x).table ((S x).pin.symm (w,true)).1
      ((S x).pin.symm (w,true)).2) (scan.active x (w,false))ᵀ at h
    rw [he] at h
    rw [side]
    exact h
  · have hf : Physical.dual (S x).pin v i = false := Bool.eq_false_of_not_eq_true side
    have he : (S x).pin.symm (w,false) = ⟨v,i⟩ := by
      apply (S x).pin.injective
      rw [Equiv.apply_symm_apply,hd,hf]
    have h := (scan.active_range x (w,false)).1
    change Images.Range (Physical.localFlatten (S x).table ((S x).pin.symm (w,false)).1
      ((S x).pin.symm (w,false)).2) (scan.active x (w,false)) at h
    rw [he] at h
    rw [hf]
    exact h

omit [(x : X) → Fintype (J x)] in
theorem TerminalProjectors.value_sectors (projectors : TerminalProjectors (l := l) model scan θ)
    {A : Head → Fin d → Type} [∀ w j,Fintype (A w j)]
    (U : ∀ w j,Matrix D (A w j) (J w.1)) (V : ∀ w j,Matrix (A w j) D (J w.1))
    (uv : ∀ w j,U w j * V w j = projectors.P w j) (vu : ∀ w j,V w j * U w j = 1)
    (x : X) : algebraMap (K x) (J x) (S x).value =
      ∑ q : (S x).C → Fin d,(S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun w => U ⟨x,w⟩) (fun w => V ⟨x,w⟩) q := by
  apply Data.value_terminal_sectors (S x) (algebraMap (K x) (J x))
    (fun w => U ⟨x,w⟩) (fun w => V ⟨x,w⟩) (fun w => scan.active x (w,false))
    (fun w => projectors.P ⟨x,w⟩) (fun w => projectors.padded ⟨x,w⟩)
    (fun w => uv ⟨x,w⟩) (fun w => vu ⟨x,w⟩) (fun w => projectors.total ⟨x,w⟩)
  exact scan.active_at_head x

end Holant.Oracle.Modular
