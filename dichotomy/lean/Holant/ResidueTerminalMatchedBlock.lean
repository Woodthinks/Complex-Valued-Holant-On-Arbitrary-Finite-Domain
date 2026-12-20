import Holant.MachineTerminalIntegralBlock
import Holant.ResidueTerminalProjectors
import Holant.MachineTerminalRankComparisons

/-! The sector projectors selected at the real terminal heads provide
the matched integral frames for the physical block contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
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
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → Fintype (J x)] in
/-- The input contraction may use arbitrary integral physical block
coefficients; its frame projectors are taken from the actual heads. -/
theorem matched_block_frames (x : X)
    (selected : ∀ c : (S x).C,Cut.Used (heads.P ⟨x,c⟩))
    (f : ∀ v : (S x).W,((S x).I v → D) → (model x).model.place.A) :
    ∃ (B : (S x).C → Matrix D D (Ω x))
      (U : ∀ c,Matrix D (Fin (B c).rank) ℂ)
      (V : ∀ c,Matrix (Fin (B c).rank) D ℂ)
      (u : ∀ c,Matrix D (Fin (B c).rank) (Ω x))
      (v : ∀ c,Matrix (Fin (B c).rank) D (Ω x)),
      (∀ c, let w : Head := ⟨x,c⟩
        Along (model x).model.place
          (Controlled.conj (terminalFrame model w).source.g
            ((terminalHead model w).U.E (heads.tag w (selected c)))) (B c) ∧
        (heads.P w (selected c).val).map (θ x).toRingHom = (terminalFrame model w).numeric.push (B c) ∧
        Along (model x).model.place (U c) (u c) ∧ Along (model x).model.place (V c) (v c) ∧
        U c * V c = Controlled.conj (terminalFrame model w).source.g
          ((terminalHead model w).U.E (heads.tag w (selected c))) ∧
        V c * U c = 1 ∧ u c * v c = B c ∧ v c * u c = 1) ∧
      ∀ w (z : ∀ i : (S x).I w,Fin (B (edge (S x).pin w i)).rank),
        Scalar (model x).model.place
          (compressActive (S x).pin U V (fun w y => (model x).model.place.A.subtype (f w y)) w z)
          (compressActive (S x).pin u v (fun w y => (model x).model.place.reduce (f w y)) w z) := by
  let m := (model x).model
  let _ : CharP (Ω x) m.p := m.characteristic
  have largeSq : d ^ 2 < m.p := (max_lt_iff.mp (max_lt_iff.mp m.conditions.scanBound).2).1
  have large : d < m.p := by have h : 0 < d := Fintype.card_pos; nlinarith
  let P (c : (S x).C) : Matrix D D ℂ :=
    Controlled.conj (terminalFrame model ⟨x,c⟩).source.g
      ((terminalHead model ⟨x,c⟩).U.E (heads.tag ⟨x,c⟩ (selected c)))
  have Pidem (c : (S x).C) : P c * P c = P c := by
    rw [show P c = _ from rfl,← Controlled.conj_mul,
      (terminalHead model ⟨x,c⟩).U.panel.sectors.idem]
  choose B along eq using fun c => heads.scalar ⟨x,c⟩ (selected c)
  obtain ⟨U,V,u,v,frames,coeff⟩ :=
    matched_sector_frames (S x).pin m.place P B along Pidem large f
  exact ⟨B,U,V,u,v,fun c => ⟨along c,eq c,frames c⟩,coeff⟩

end Holant.Oracle.Modular.TerminalProjectors
