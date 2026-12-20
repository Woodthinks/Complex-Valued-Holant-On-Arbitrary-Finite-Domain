import Holant.MachineRegisteredTrialShape

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
open Oracle.Transfer UniformNormalMenus Pauli.Sites.Selection.Plan.Viewed

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection


private theorem axis_transport {I U : Type} (Y : I → Type) (u w : I) (eq : u = w)
    (y : ∀ k,Y k) (e : U ≃ Y u) (z : U) (h : y u = e z) :
    y w = (e.trans (Equiv.cast (congrArg Y eq))) z := by
  subst w
  exact h

omit [(x : X) → Fintype (J x)] in
/-- All coordinate premises are supplied by the actual physical slot
numbers, including independently numbered incidences of a self-loop. -/
theorem shapeBond_iff_physical_actual
    (book : ∀ x,NormalBook (model x).model)
    (a : (W).LabelsAt v) (labels : (heads.visitPhysicalRows request a).val = (request).labels)
    (large : d ^ 2 < p root) (live : heads.visitCompressedLive joint request)
    (i j : (W).Positions v) (different : i ≠ j)
    (source : physicalAxis heads joint t q i.1 i.2 = sourceAxis heads joint t q)
    (target : physicalAxis heads joint t q j.1 j.2 = targetAxis heads joint t q)
    (align : Letter (D := D) t (sourceAxis heads joint t q) ≃ Letter (D := D) t (targetAxis heads joint t q)) :
    ∀ R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a,
      shapeBond heads joint t (sourceAxis heads joint t q) (targetAxis heads joint t q)
        (axes_ne heads joint t q) align q ↔ R₀.ready.Bond i j := by
  let first : (W).Row v a i ≃ Letter (D := D) t (sourceAxis heads joint t q) :=
    (physicalAxisLetter heads joint t q a labels large i).trans (Equiv.cast (congrArg (Letter (D := D) t) source))
  let second : (W).Row v a j ≃ Letter (D := D) t (targetAxis heads joint t q) :=
    (physicalAxisLetter heads joint t q a labels large j).trans (Equiv.cast (congrArg (Letter (D := D) t) target))
  have firstRead (z : Pauli.Change.Config ((W).Row v a)) :
      physicalRowEquiv heads joint t q a labels large z (sourceAxis heads joint t q) = first (z i) := by
    exact axis_transport (Letter (D := D) t) _ _ source (physicalRowEquiv heads joint t q a labels large z) (physicalAxisLetter heads joint t q a labels large i) (z i) (physicalRowEquiv_axis heads joint t q a labels large z i)
  have secondRead (z : Pauli.Change.Config ((W).Row v a)) :
      physicalRowEquiv heads joint t q a labels large z (targetAxis heads joint t q) = second (z j) := by
    exact axis_transport (Letter (D := D) t) _ _ target (physicalRowEquiv heads joint t q a labels large z) (physicalAxisLetter heads joint t q a labels large j) (z j) (physicalRowEquiv_axis heads joint t q a labels large z j)
  have restRead (x y : Pauli.Change.Config ((W).Row v a))
      (same : ∀ k,k ≠ i → k ≠ j → x k = y k) :
      ∀ k,k ≠ sourceAxis heads joint t q → k ≠ targetAxis heads joint t q →
        physicalRowEquiv heads joint t q a labels large x k =
          physicalRowEquiv heads joint t q a labels large y k := by
    intro k hi hj
    exact physicalRowEquiv_restRead heads joint t q a labels large i j x y same k
      (fun h => hi (h.trans source)) (fun h => hj (h.trans target))
  have actual := shapeBond_iff_physical heads joint t q book a labels large live i j different
    first second firstRead secondRead restRead align
  exact actual

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
