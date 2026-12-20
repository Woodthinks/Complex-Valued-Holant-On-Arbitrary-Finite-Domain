import Holant.MachineRegisteredMaskNumbering
import Holant.ResidueTerminalPortRouteFrames

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

theorem gauge_at_change {I D K X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Field K]
    {P Q : Matrix X X K} (E : I → Type) [∀ j,Fintype (E j)]
    (U V : ∀ j,Matrix (E j) (E j) K)
    {i j : I} (same : i = j) (e : D ≃ E i) (f : D ≃ E j)
    (letter : f = e.trans (Equiv.cast (congrArg E same)))
    (physical : SlotLift P D) (searched : SlotLift Q D) (side : Bool)
    (A B : Matrix D D K) (ab : A * B = 1) (ba : B * A = 1)
    (slot : searched.U = physical.U * stack B A ∧ searched.V = stack A B * physical.V)
    (u : U i = (if side then Bᵀ else A).submatrix e.symm e.symm)
    (v : V i = (if side then Aᵀ else B).submatrix e.symm e.symm) :
    GaugeAt physical searched side f (U j) (V j) :=
  ⟨A,B,ab,ba,slot.1,slot.2,gauge_at_letter E U same e f letter u,
    gauge_at_letter E V same e f letter v⟩

end Holant.Oracle.Transfer.SlotLift

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "W" => (model x).model.scan.Selection

open Holant.Oracle.Transfer
local notation "Obj" => (fun (v : Fin (G x).vertices) (r : ports (G x) v) =>
  ((W).item ⟨v,r⟩).L)

omit [∀ x,Fintype (J x)] in
theorem gauge_from_physical_uv (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (r : ports (G x) v) (u : (Obj v r).I) (large : d ^ 2 < p x) (small : d < p x)
    {I : Type} (E : I → Type) [∀ j,Fintype (E j)]
    (U V : ∀ j, Matrix (E j) (E j) (Ω x)) {i j : I} (same : i = j)
    (e : (Obj v r).T (a r) u ≃ E i) (f : (Obj v r).T (a r) u ≃ E j)
    (letter : f = e.trans (Equiv.cast (congrArg E same)))
    (A B : Matrix ((Obj v r).T (a r) u) ((Obj v r).T (a r) u) (Ω x))
    (ab : A * B = 1) (ba : B * A = 1)
    (slot :
      stack (heads.physicalPortSearchedU joint x v a r large)
        (heads.physicalPortSearchedV joint x v a r large) *
        slotEmbedding (K := Ω x) (A := (Obj v r).T (a r)) u =
      (stack (heads.physicalPortMaskU x v a r) (heads.physicalPortMaskV x v a r) *
        slotEmbedding (K := Ω x) (A := (Obj v r).T (a r)) u) * stack B A ∧
      slotReadback (K := Ω x) (A := (Obj v r).T (a r)) u *
        stack (heads.physicalPortSearchedV joint x v a r large) (heads.physicalPortSearchedU joint x v a r large) =
      stack A B * (slotReadback (K := Ω x) (A := (Obj v r).T (a r)) u *
          stack (heads.physicalPortMaskV x v a r) (heads.physicalPortMaskU x v a r)))
    (readU : U i = (if dual (Many.ends (G x)) v r then Bᵀ else A).submatrix e.symm e.symm)
    (readV : V i = (if dual (Many.ends (G x)) v r then Aᵀ else B).submatrix e.symm e.symm) :
    SlotLift.GaugeAt (heads.physicalPortMaskRouteSlot x v a r u small)
      (heads.physicalPortSearchedRouteSlot joint x v a r u large)
      (dual (Many.ends (G x)) v r) f (U j) (V j) :=
  SlotLift.gauge_at_change E U V same e f letter
    (heads.physicalPortMaskRouteSlot x v a r u small)
    (heads.physicalPortSearchedRouteSlot joint x v a r u large)
    (dual (Many.ends (G x)) v r) A B ab ba slot readU readV

end Holant.Oracle.Modular.TerminalProjectors
