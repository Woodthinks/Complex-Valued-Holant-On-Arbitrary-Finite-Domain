import Holant.MachineRegisteredTrialOrth
import Holant.MachineRouteSpinSupport

/-! The spin blocks of an arithmetic row are the underlying central
projectors in wire orientation. An unused letter has zero transfer. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel Oracle.Chart Oracle.Chart.Transfer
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
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩




open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable (x : X)
local notation "E₀" => Sites.Selection.matrixAlphabet D

def trialSpin (s : Oracle.Tour.End ((S x).formalSize d)) (j : Fin d) : Matrix D D (Ω x) :=
  (oriented s.2 (heads.P ⟨x,(S x).formalWire s⟩ j)).map (θ x).toRingHom

omit [(x : X) → Fintype (J x)] in
theorem trialSpin_orth (s : Oracle.Tour.End ((S x).formalSize d)) (i j : Fin d) (dist : i ≠ j) :
    heads.trialSpin x s i * heads.trialSpin x s j = 0 := by
  rw [trialSpin,trialSpin,← Matrix.map_mul]
  have annihilate : oriented s.2 (heads.P ⟨x,(S x).formalWire s⟩ i) *
      oriented s.2 (heads.P ⟨x,(S x).formalWire s⟩ j) = 0 := by
    cases s.2
    · exact (heads.padded _).orth i j dist
    · rw [oriented_true,oriented_true,← Matrix.transpose_mul,
        (heads.padded _).orth j i dist.symm,Matrix.transpose_zero]
  rw [annihilate,Matrix.map_zero _ (map_zero _)]

omit [(x : X) → Fintype (J x)] in
theorem trialSpin_support (s : Oracle.Tour.End ((S x).formalSize d)) (i : Fin d) :
    let P := Y (heads.trialSpin x s i)
    let B := ((heads.trialSector x s i).submatrix (E₀).symm (E₀).symm).map (θ x).toRingHom
    P * B = B ∧ B * P = B := by
  let a : Data.HeadRequest S := ⟨x,(S x).formalWire s⟩
  let U := oriented s.2 (heads.P a i)
  let R := (heads.trialSector x s i).submatrix (E₀).symm (E₀).symm
  have support : Y U * R = R ∧ R * Y U = R := by
    by_cases live : heads.P a i ≠ 0
    · have eq : R = oriented s.2 (heads.guardedSlot a i ((S x).formalSlot s)) := by
        unfold R
        rw [trialSector,ite_eq_left live,Data.routeProjector,Matrix.submatrix_submatrix,
          Equiv.self_comp_symm,Matrix.submatrix_id_id]
        rfl
      rw [eq]
      obtain ⟨left,right⟩ := heads.guardedSlot_support a ⟨i,live⟩ ((S x).formalSlot s)
      unfold U
      cases s.2
      · exact ⟨left,right⟩
      · rw [oriented_true,oriented_true]
        have eqY (M : Matrix D D (J x)) : Y Mᵀ = (Y M)ᵀ := by
          ext
          rfl
        rw [eqY,← Matrix.transpose_mul,← Matrix.transpose_mul]
        exact ⟨congrArg Matrix.transpose right,congrArg Matrix.transpose left⟩
    · have eq : R = 0 := by
        unfold R
        rw [trialSector,ite_eq_right live]
        rfl
      rw [eq,Matrix.zero_mul,Matrix.mul_zero]
      exact ⟨rfl,rfl⟩
  have eq : Y (heads.trialSpin x s i) = (Y U).map (θ x).toRingHom :=
    (conjugation_map (θ x).toRingHom U U).symm
  change Y (heads.trialSpin x s i) * R.map (θ x).toRingHom = R.map (θ x).toRingHom ∧
    R.map (θ x).toRingHom * Y (heads.trialSpin x s i) = R.map (θ x).toRingHom
  rw [eq,← Matrix.map_mul,← Matrix.map_mul,support.1,support.2]
  exact ⟨rfl,rfl⟩

end Holant.Oracle.Modular.TerminalProjectors
