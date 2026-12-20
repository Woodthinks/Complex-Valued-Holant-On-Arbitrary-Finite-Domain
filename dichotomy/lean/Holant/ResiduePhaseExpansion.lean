import Holant.ResiduePhaseRowExpansion

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "m" => (model x)
local notation "n" => (model x).model
local notation "pin" => (Many.ends (G x))

private theorem expansion_unit {k E R : Type} [Field k] [Fintype R] {l r : DecidableEq E}
    {X : Matrix E R k} {Y : Matrix R E k}
    (h : X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E k l _ _))) :
    X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E k r _ _)) := by
  cases Subsingleton.elim l r
  exact h

abbrev PortExpansion (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (large : d ^ 2 < p x) {L : Type} [Fintype L] [DecidableEq L] {A : L → Type}
    [∀ r,Fintype (A r)] [∀ r,DecidableEq (A r)] (number : (W).Positions v ↪ L)
    (letter : ∀ r,(W).Row v a r ≃ A (number r))
    (word : Config ((W).Row v a) ≃ (∀ r,A r))
    (output : (∀ r,A r) → Ω x) : Prop :=
    ∃ (c : Ω x) (U Uinv : ∀ k : L,Matrix (A k) (A k) (Ω x)),
      c ≠ 0 ∧ (∀ k,U k * Uinv k = 1 ∧ Uinv k * U k = 1) ∧
      output =
        c • (Weyl.kron U *ᵥ (fun y => Descent.reduce (model x).model.place
          (model x).model.actualPrimal v
          ((B).word v a ((word).symm y)))) ∧
      ∃ (localc : Holant.Oracle.Modular.ports (G x) v → Ω x)
        (X Z : ∀ i : Holant.Oracle.Modular.ports (G x) v,∀ s : ((W).item ⟨v,i⟩).L.I,
          Matrix (((W).item ⟨v,i⟩).L.T (a i) s) (((W).item ⟨v,i⟩).L.T (a i) s) (Ω x)),
        (∀ i,localc i ≠ 0) ∧ (∀ i s,X i s * Z i s = 1) ∧ (∀ i s,Z i s * X i s = 1) ∧
        (∀ i,heads.physicalPortSearchedV joint x v a i large * heads.physicalPortMaskU x v a i =
          localc i • Weyl.kron (X i)) ∧
        (∀ i,heads.physicalPortMaskV x v a i * heads.physicalPortSearchedU joint x v a i large =
          (localc i)⁻¹ • Weyl.kron (Z i)) ∧
        (∀ i s,stack (heads.physicalPortSearchedU joint x v a i large)
              (heads.physicalPortSearchedV joint x v a i large) *
              slotEmbedding (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) s =
            (stack (heads.physicalPortMaskU x v a i) (heads.physicalPortMaskV x v a i) *
              slotEmbedding (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) s) * stack (Z i s) (X i s) ∧
          slotReadback (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) s *
              stack (heads.physicalPortSearchedV joint x v a i large)
                (heads.physicalPortSearchedU joint x v a i large) =
            stack (X i s) (Z i s) *
              (slotReadback (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) s *
                stack (heads.physicalPortMaskV x v a i) (heads.physicalPortMaskU x v a i))) ∧
        (∀ i s,U (number ⟨i,s⟩) =
          (if dual (Many.ends (G x)) v i then (Z i s)ᵀ else X i s).submatrix
            (letter ⟨i,s⟩).symm
            (letter ⟨i,s⟩).symm) ∧
        (∀ i s,Uinv (number ⟨i,s⟩) =
          (if dual (Many.ends (G x)) v i then (X i s)ᵀ else Z i s).submatrix
            (letter ⟨i,s⟩).symm
            (letter ⟨i,s⟩).symm)

omit [∀ x,Fintype (J x)] in
theorem port_expansion (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (large : d ^ 2 < p x) {L : Type} [Fintype L] [DecidableEq L] {A : L → Type}
    [∀ r,Fintype (A r)] [∀ r,DecidableEq (A r)] (number : (W).Positions v ↪ L)
    (letter : ∀ r,(W).Row v a r ≃ A (number r))
    (word : Config ((W).Row v a) ≃ (∀ r,A r))
    (coords : ∀ z r,word z (number r) = letter r (z r))
    (padding : ∀ k,(∀ r,number r ≠ k) → Subsingleton (A k))
    (output : (∀ r,A r) → Ω x)
    (read : (fun z => output (word z)) = fun z =>
       portCompress (fun i => dual pin v i)
         (fun i => heads.physicalPortSearchedU joint x v a i large)
         (fun i => heads.physicalPortSearchedV joint x v a i large)
         (algebraMap (K x) (Ω x) ∘ (S x).table v)
         (Slot.Array.group ((W).grids v) a z)) :
    heads.PortExpansion joint x v a large number letter word output := by
  exact (heads.physical_row_expansion joint x v a large number letter word coords padding
    output read).elim fun c hc => hc.elim fun U hU => hU.elim fun V hv =>
      ⟨c,U,V,hv.1,(fun r => ⟨expansion_unit (hv.2.1 r).1,expansion_unit (hv.2.1 r).2⟩),hv.2.2⟩

end Holant.Oracle.Modular.TerminalProjectors
