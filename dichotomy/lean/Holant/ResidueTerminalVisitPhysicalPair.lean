import Holant.ResidueTerminalVisitNumericalBond
import Holant.ResidueTerminalVisitBondCompare
import Holant.ResidueTerminalVisitAnyPositions
import Holant.ResidueTerminalBookPhysicalBlock
import Holant.ResidueTerminalBookBond
import Holant.ResidueTerminalNativeBondInverse
import Holant.ResiduePhasePairCut

/-! An active numerical bond supplies an invertible physical pair
factor in the full fixed-shape visit coordinates. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
open Pauli.Sites.Selection.Plan.Viewed
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

variable (book : ∀ x,NormalBook (model x).model)
  (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin)) (live : heads.visitCompressedLive joint (q.val.val.val))
  (bond : heads.visitNumericalBond joint (q.val.val.val))
  (align : Letter (D := D) t (sourceAxis heads joint t q) ≃ Letter (D := D) t (targetAxis heads joint t q))

attribute [local instance] VisitBranch.letterNonempty

private theorem axis_by_eq {I A : Type} {V : I → Type} (word : A → ∀ i,V i)
    {U : Type} (get : A → U) {i j : I} (letter : U ≃ V i) (e : i = j)
    (read : ∀ x,word x i = letter (get x)) :
    ∀ x,word x j = (letter.trans (Equiv.cast (congrArg V e))) (get x) := by
  subst j
  exact read

include book live bond

set_option maxHeartbeats 2900000 in
omit [(x : X) → Fintype (J x)] in
/-- Both loop incidences retain their own sector and their own letter
equivalence while the physical pair is transferred to branch axes. -/
theorem physical_pair_certificate_origin :
    let i := sourceAxis heads joint t q
    let j := targetAxis heads joint t q
    let g : Config (D := D) t → Ω root := fun y =>
      Descent.reduce (model root).model.place (model root).model.actualPrimal v
        ((B).word v a ((physicalRowEquiv heads joint t q a labels large).symm y))
    ∃ (physicalI physicalJ : (W).Positions v) (different : physicalI ≠ physicalJ)
      (first : (W).Row v a physicalI ≃ Letter (D := D) t i) (second : (W).Row v a physicalJ ≃ Letter (D := D) t j)
      (slice : PairRest (D := (W).Row v a) physicalI physicalJ)
      (Q : Matrix (Letter (D := D) t i) (Letter (D := D) t j) (Ω root))
      (Qback : Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω root)) (base : Config (D := D) t),
      physicalAxis heads joint t q physicalI.1 physicalI.2 = i ∧
      physicalAxis heads joint t q physicalJ.1 physicalJ.2 = j ∧
      Q = (readPairColumn physicalI physicalJ different (fun z =>
        Descent.reduce (model root).model.place (model root).model.actualPrimal v ((B).word v a z)) slice).submatrix
          first.symm second.symm ∧
      Q.submatrix id align * Qback = 1 ∧ Qback * Q.submatrix id align = 1 ∧
      Q (base i) (base j) ≠ 0 ∧
      (∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
        g x * Q (y i) (y j) = g y * Q (x i) (x j)) ∧
      ∃ (source : physicalAxis heads joint t q physicalI.1 physicalI.2 = i)
        (target : physicalAxis heads joint t q physicalJ.1 physicalJ.2 = j),
        (request).start = routeFormalEnd (model := model) root ⟨⟨v,physicalI.1⟩,physicalI.2⟩ ∧
        Data.formalFlip (request).finish =
          routeFormalEnd (model := model) root ⟨⟨v,physicalJ.1⟩,physicalJ.2⟩ ∧
        first = (physicalAxisLetter heads joint t q a labels large physicalI).trans
          (Equiv.cast (congrArg (Letter (D := D) t) source)) ∧
        second = (physicalAxisLetter heads joint t q a labels large physicalJ).trans
          (Equiv.cast (congrArg (Letter (D := D) t) target)) := by
  refine (heads.visit_physical_positions request q.val.property q.val.val.property).elim
    fun i hi => hi.elim fun j ends => ?_
  have different := ends.1
  have start := ends.2.1
  have finish := ends.2.2
  let occupied : Occupied W ((model root).model.scan.r.updated (model root).model.scan.adjusted
      (book root).original) v :=
    ⟨a,(heads.visit_compressed_live_iff_physical joint book request a labels).mp live⟩
  let P := (book root).physicalBlock v occupied
  have physicalBond :=
    (numericalBond_iff_physical_actual heads joint t q book a labels large live i j different start finish P).mp bond
  have source := physicalAxis_eq_source heads joint t q i.1 i.2 start
  have target := physicalAxis_eq_target heads joint t q j.1 j.2 finish
  let first : (W).Row v a i ≃ Letter (D := D) t (sourceAxis heads joint t q) :=
    (physicalAxisLetter heads joint t q a labels large i).trans (Equiv.cast (congrArg (Letter (D := D) t) source))
  let second : (W).Row v a j ≃ Letter (D := D) t (targetAxis heads joint t q) :=
    (physicalAxisLetter heads joint t q a labels large j).trans (Equiv.cast (congrArg (Letter (D := D) t) target))
  let physicalAlign := first.trans (align.trans second.symm)
  have compatible (x : (W).Row v a i) : second (physicalAlign x) = align (first x) := by
    simp [physicalAlign]
  let word := physicalRowEquiv heads joint t q a labels large
  have firstRead := axis_by_eq (V := Letter (D := D) t) word (fun x => x i)
    (physicalAxisLetter heads joint t q a labels large i) source
    (fun x => physicalRowEquiv_axis heads joint t q a labels large x i)
  have secondRead := axis_by_eq (V := Letter (D := D) t) word (fun x => x j)
    (physicalAxisLetter heads joint t q a labels large j) target
    (fun x => physicalRowEquiv_axis heads joint t q a labels large x j)
  have restRead (x y : Pauli.Change.Config ((W).Row v a)) (same : ∀ k,k ≠ i → k ≠ j → x k = y k) :
      ∀ k,k ≠ sourceAxis heads joint t q → k ≠ targetAxis heads joint t q → word x k = word y k := by
    intro k hk hl
    exact physicalRowEquiv_restRead heads joint t q a labels large i j x y same k
      (fun e => hk (e.trans source)) (fun e => hl (e.trans target))
  let native : Pauli.Change.Config ((W).Row v a) → Ω root := fun z =>
    Descent.reduce (model root).model.place (model root).model.actualPrimal v ((B).word v a z)
  have line := (book root).native_bond_residue_oneLine v occupied P i j different physicalAlign physicalBond
  refine ((book root).bond_native_slice_invertible v occupied P i j different physicalBond).elim
    fun slice hs => hs.elim fun inverse hinverse => ?_
  have result := reindexed_numbered_pair_cut (A := (W).Row v a) («B» := Letter (D := D) t) i j different (sourceAxis heads joint t q) (targetAxis heads joint t q)
      (axes_ne heads joint t q) physicalAlign align first second word firstRead secondRead restRead
      compatible native line slice inverse hinverse
  refine result.elim fun Q hQ => hQ.elim fun Qback hB => hB.elim fun base cert => ?_
  exact ⟨i,j,different,first,second,slice,Q,Qback,base,source,target,cert.1,cert.2.1,
    cert.2.2.1,cert.2.2.2.1,cert.2.2.2.2,
    source,target,start,finish,rfl,rfl⟩

omit [∀ x,Fintype (J x)] in
theorem physical_pair_certificate :
    let i := sourceAxis heads joint t q
    let j := targetAxis heads joint t q
    let g : Config (D := D) t → Ω root := fun y =>
      Descent.reduce (model root).model.place (model root).model.actualPrimal v
        ((B).word v a ((physicalRowEquiv heads joint t q a labels large).symm y))
    ∃ (Q : Matrix (Letter (D := D) t i) (Letter (D := D) t j) (Ω root))
      (Qback : Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω root)) (base : Config (D := D) t),
      Q.submatrix id align * Qback = 1 ∧ Qback * Q.submatrix id align = 1 ∧
      Q (base i) (base j) ≠ 0 ∧
      ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
        g x * Q (y i) (y j) = g y * Q (x i) (x j) := by
  have pair := physical_pair_certificate_origin heads joint t q book a labels large live bond align
  refine pair.elim fun _ hi => hi.elim fun _ hj => hj.elim fun _ hd =>
    hd.elim fun _ hr => hr.elim fun _ hs => hs.elim fun _ hw =>
    hw.elim fun Q hQ => hQ.elim fun Qback hb => hb.elim fun base cert => ?_
  have inv := cert.2.2.2
  exact ⟨Q,Qback,base,inv.1,inv.2.1,inv.2.2.1,inv.2.2.2.1⟩

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
