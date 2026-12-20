import Holant.ResidueBookedDirectCenter
import Holant.ResidueRegisteredMask

/-! The physical hit predicate induces the terminal line code after reindexing by the searched block alphabet. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical ComplexOrder MatrixOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

open Pauli.UniformCenter

variable (x : X)

local notation "Z" => (model x).model
local notation "W" => (model x).model.scan.Selection
local notation "f" => ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase)

omit [(x : X) → Fintype (J x)] in
theorem centers_of_hit (k : (S x).C × Fin d)
    (ready : ∀ i : (terminalHead model ⟨x,k.1⟩).U.L.I,
      (terminalHead model ⟨x,k.1⟩).U.Realizes i
        (fun j => (W).hit f ⟨headAt (Many.ends (G x)) k.1,j,i⟩)) :
    heads.SectorCenters x k := by
  let w : Data.HeadRequest S := ⟨x,k.1⟩
  let U := (terminalHead model w).U
  let e₀ := heads.selectedTag w
  let p := headAt (Many.ends (G x)) k.1
  let H := (Z).restart.valid
  intro slot number
  let hit := fun j : U.J => (W).hit f ⟨p,j,slot⟩
  obtain ⟨mark,gate⟩ := ready slot
  let M := U.mask slot hit mark
  refine ⟨M ∘ e₀,fun i => U.mask_positive slot mark (e₀ i),?_,?_⟩
  · have eq : Channel.Register.control (U.E ∘ e₀) (M ∘ e₀) =
        Channel.Register.control U.E M :=
      e₀.sum_comp (fun j => Matrix.kronecker (U.E j) (M j))
    rw [eq]
    exact gate
  intro i
  let j := Data.TerminalAlphabet.select heads.P w i
  constructor
  · intro h
    have eq : slot = h.choose_spec.choose :=
      (heads.numberedSlots w).injective (number.trans h.choose_spec.choose_spec.1.symm)
    subst slot
    let basis := heads.pointBasis x k.1 k.2 j h
    let perm := finCongr (heads.pointCount_marked x k.1 k.2 j h)
    have same := heads.sectorLine_marked x k i h
    dsimp only at same
    rw [same]
    refine (U.mask_true _ H mark (j := e₀ i) h.choose_spec.choose_spec.2.2 basis).trans ?_
    exact (perm.sum_comp (fun t => Channel.outer
      (Slot.Hilbert.packetLine (U.L.position h.choose_spec.choose (e₀ i)) basis.T t))).symm
  · intro absent
    have off : ¬hit (e₀ i) := fun on =>
      absent ⟨Data.TerminalAlphabet.select_live heads.P w i,slot,number,mark (e₀ i) on,on⟩
    refine ⟨(Fintype.card (U.L.T (e₀ i) slot × U.L.T (e₀ i) slot) : ℂ)⁻¹,
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),?_⟩
    exact U.mask_false slot mark off

omit [(x : X) → Fintype (J x)] in
theorem directCodes_of_realized
    (ready : ∀ p i,((W).item p).Realizes i (fun j => (W).hit f ⟨p,j,i⟩)) :
    heads.DirectCodes x :=
  heads.directCodes_of_centers x fun k =>
    heads.centers_of_hit x k (ready (headAt (Many.ends (G x)) k.1))

end Holant.Oracle.Modular.TerminalProjectors
