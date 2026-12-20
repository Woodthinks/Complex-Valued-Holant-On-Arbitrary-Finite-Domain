import Holant.ResidueTerminalCorner
import Holant.ResidueTerminalRouteProduction
import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalVisitExit

/-! Guard each unused sector before forming arithmetic rows. The
guarded indices are zero and distinct live slots factor through
orthogonal central sectors. -/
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



variable (x : X)

open Oracle.Chart.JointFrame Pauli.Sites.Scan ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Kronecker

omit [(x : X) → Fintype (J x)] in
theorem slot_sectors_orth (a : Data.HeadRequest S) (s : Fin d)
    (i j : Cut.Used (heads.P a)) (dist : i.val ≠ j.val) :
    heads.guardedSlot a i.val s * heads.guardedSlot a j.val s = 0 := by
  have annihilate : Y (heads.P a i.val) * Y (heads.P a j.val) = 0 := by
    have eq (A : Matrix D D (J a.1)) : Y A = stack A A := by
      rw [Y,conjugation_eq_pair]
      rfl
    rw [eq,eq,stack_mul,(heads.padded a).orth _ _ dist]
    simp [stack]
  rw [← (heads.guardedSlot_support a i s).2,← (heads.guardedSlot_support a j s).1,
    Matrix.mul_assoc,← Matrix.mul_assoc (Y _),annihilate,Matrix.zero_mul,Matrix.mul_zero]

def trialSector (s : Oracle.Tour.End ((S x).formalSize d)) (j : Fin d) :
    Matrix (Fin (Fintype.card (D × D))) (Fin (Fintype.card (D × D))) (J x) :=
  if heads.P ⟨x,(S x).formalWire s⟩ j ≠ 0 then
    Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D) x s j
  else 0

omit [(x : X) → Fintype (J x)] in
theorem trialSector_orth (s : Oracle.Tour.End ((S x).formalSize d)) (i j : Fin d) (dist : i ≠ j) :
    heads.trialSector x s i * heads.trialSector x s j = 0 := by
  let a : Data.HeadRequest S := ⟨x,(S x).formalWire s⟩
  by_cases hi : heads.P a i ≠ 0
  · by_cases hj : heads.P a j ≠ 0
    · rw [trialSector,trialSector,ite_eq_left hi,ite_eq_left hj,Data.routeProjector,Data.routeProjector,
        Matrix.submatrix_mul_equiv]
      let u : Cut.Used (heads.P a) := ⟨i,hi⟩
      let v : Cut.Used (heads.P a) := ⟨j,hj⟩
      have annihilate : Data.formalSlotProjector heads.routeTable x s i *
          Data.formalSlotProjector heads.routeTable x s j = 0 := by
        unfold Data.formalSlotProjector
        cases s.2
        · exact heads.slot_sectors_orth a ((S x).formalSlot s) u v dist
        · rw [oriented_true,oriented_true,← Matrix.transpose_mul]
          change (heads.guardedSlot a j ((S x).formalSlot s) *
            heads.guardedSlot a i ((S x).formalSlot s))ᵀ = 0
          rw [heads.slot_sectors_orth a _ v u dist.symm,Matrix.transpose_zero]
      rw [annihilate]
      rfl
    · rw [trialSector,trialSector,ite_eq_right hj,Matrix.mul_zero]
  · rw [trialSector,ite_eq_right hi,Matrix.zero_mul]

end Holant.Oracle.Modular.TerminalProjectors
