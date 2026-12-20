import Holant.MachineRegisteredLineUnion
import Holant.MachineRegisteredDirectMarginal
import Holant.ClassicalRouteSharedComparison

/-! A catalogue in the tape order of the actual physical packets.
The first projection of the line name is exactly the comparison
needed for each registered coordinate of the route panel. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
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



open Oracle.Routing ClassicalSum Data.TerminalLineAlphabet

variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

include pop in
omit [∀ x,Fintype (J x)] in
theorem lineName_exists (k : (S x).C × Fin d) :
    Nonempty (LineName heads.P heads.pointCount x k) :=
  ⟨⟨⟨0,pop k.1⟩,⟨0,heads.pointCount_positive x k.1 k.2 _⟩⟩⟩

def pointNameEquiv (k : (S x).C × Fin d) :
    Fin (keys (l := d^2) heads.P heads.pointCount x k).length ≃
      LineName heads.P heads.pointCount x k :=
  lineUnion heads.P heads.pointCount x k
    (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k)

variable (code : heads.DirectCodes x)

def directLineCatalog : Display.Catalog (model x).model.restart.pool
    (fun k : (S x).C × Fin d => Fin (keys (l := d^2) heads.P heads.pointCount x k).length) where
  A _ := D × D
  P k := Pauli.Physical.matrices
    ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1))
  E k := heads.directLine x k ∘ heads.pointNameEquiv x pop k
  code k := (code k).rename (heads.pointNameEquiv x pop k)

omit [∀ x,Fintype (J x)] in
theorem directLineCatalog_reads (k : (S x).C × Fin d) :
    Display.Reads (model x).model.restart.pool
      ((heads.directLineCatalog x pop code).P k) ((heads.directLineCatalog x pop code).E k)
      ((heads.physicalCatalog x).P k.1) ((heads.physicalCatalog x).E k.1)
      (Sigma.fst ∘ heads.pointNameEquiv x pop k) :=
  (heads.directLine_reads x code k).rename (heads.pointNameEquiv x pop k)

variable {w n r : ℕ} {Q : Type} [Field Q] [DecidableEq Q] (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (site : Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x) n (Fintype.card D) r Q)
  (guide : Oracle.Tour.Guide n (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : site.Limited guide w)

local notation "Lines" => Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x
local notation "Panel" => Oracle.Transfer.Site.panelRegrouped site Lines guide π limited

omit [∀ x,Fintype (J x)] in
theorem point_agreement_on_panel
    (preCatalog : Display.Catalog (model x).model.restart.pool (Panel).prefixLetters)
    (k : (S x).C × Fin d) :
    let m := (model x).model
    (((Panel).sharedFamily (heads.physicalCatalog x) (heads.directLineCatalog x pop code)
      preCatalog m.restart.valid).integral m.place.A.subtype).Realizes m.place.reduce
      (Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
      {y : (Panel).row | SameSector (l := d^2) heads.P heads.pointCount bound
        ⟨x,(Panel).physical y⟩ k (Layout.lines y k)} := by
  let m := (model x).model
  refine (Panel).line_agreement (heads.physicalCatalog x) (heads.directLineCatalog x pop code)
    preCatalog m.restart.valid m.place.A.subtype m.place.reduce k k.1
    (Sigma.fst ∘ heads.pointNameEquiv x pop k) (heads.directLineCatalog_reads x pop code k) _ ?_
  intro y
  exact sameSector_union (l := d^2) heads.P heads.pointCount bound ⟨x,(Panel).physical y⟩ k
    (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k)
    (Layout.lines y k)

end Holant.Oracle.Modular.TerminalProjectors
