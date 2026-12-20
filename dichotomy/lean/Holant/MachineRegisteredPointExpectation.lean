import Holant.MachineRegisteredPointAction
import Holant.MachineRegisteredSharedRatio

/-! On a row of matching sectors the two measurements in pointRatio
have precisely the same normalization. Their quotient is the product
of the normalized local matrix coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Many.Local
open Matrix Channel
open scoped Classical

theorem packet_identity_prod {D T : Type} [Fintype D] [DecidableEq D]
    (M : Channel.Op D) (idem : M * M = M) (ts : List T) (ne : ts ≠ []) :
    (ts.map fun _ => M).prod = M := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    by_cases eq : ts = []
    · simp [eq]
    · rw [List.map_cons,List.prod_cons,ih eq,idem]

end Holant.Many.Local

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



open Oracle.Routing ClassicalSum Data.TerminalLineAlphabet Many.Local
variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

def pointSector (q : heads.PointBlocks x) (c : (S x).C) : Channel.Op D :=
  (terminalHead model ⟨x,c⟩).U.E (heads.selectedTag ⟨x,c⟩ (q c))

def pointProduct (u : heads.PointLines x) (c : (S x).C) : Channel.Op D :=
  ((List.finRange d).map fun t =>
    heads.pointAction x (c,t) (heads.pointNameEquiv x pop (c,t) (u (c,t)))).prod

def pointExpectation (f : ∀ v,(ports (G x) v → D) → ℂ)
    (q : heads.PointBlocks x) (u : heads.PointLines x) (v : Fin (G x).vertices) : ℂ :=
  packetExpectation (Many.ends (G x)) f (heads.pointProduct x pop u) v /
    packetExpectation (Many.ends (G x)) f (heads.pointSector x q) v

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (q : heads.PointBlocks x) (u : heads.PointLines x)

omit [∀ x,Fintype (J x)] in
theorem pointAligned_name (aligned : heads.pointAligned x bound q u) (k : (S x).C × Fin d) :
    (heads.pointNameEquiv x pop k (u k)).1 = q k.1 :=
  (sameSector_union (l := d^2) heads.P heads.pointCount bound ⟨x,q⟩ k
    (fun _ => heads.pointCount_bound x k.1 k.2 _) (heads.lineName_exists x pop k) (u k)).mp
    (aligned k)

omit [∀ x,Fintype (J x)] in
theorem pointRatio_product (f : ∀ v,(ports (G x) v → D) → ℂ)
    (aligned : heads.pointAligned x bound q u) :
    heads.pointRatio x pop f q u = ∏ v,heads.pointExpectation x pop f q u v := by
  let M (t : Fin d) (c : (S x).C) :=
    heads.pointAction x (c,t) (heads.pointNameEquiv x pop (c,t) (u (c,t)))
  let B (t : Fin d) (c : (S x).C) :=
    heads.directLine x (c,t) (heads.pointNameEquiv x pop (c,t) (u (c,t)))
  let R (_ : Fin d) (c : (S x).C) := Pauli.Route.line (Channel.pack (heads.pointSector x q c))
  let N (_ : Fin d) := heads.pointSector x q
  let weight (_ : Fin d) (c : (S x).C) := (trace (heads.pointSector x q c))⁻¹
  have num (t : Fin d) (c : (S x).C) : B t c = weight t c • Channel.outer (M t c) := by
    unfold B
    rw [heads.directLine_outer,heads.pointAligned_name x pop bound q u aligned (c,t)]
    rfl
  have den (t : Fin d) (c : (S x).C) : R t c = weight t c • Channel.outer (N t c) :=
    Display.Code.matrixIdentity_formula (terminalHead model ⟨x,c⟩).U.panel.sectors
      (heads.selectedTag ⟨x,c⟩ (q c))
  have live (t : Fin d) (c : (S x).C) : weight t c ≠ 0 :=
    inv_ne_zero ((terminalHead model ⟨x,c⟩).U.panel.sectors.strict
      (heads.selectedTag ⟨x,c⟩ (q c))).ne'
  have ne : List.finRange d ≠ [] := by
    intro eq
    have h := congrArg List.length eq
    simp [Fintype.card_ne_zero] at h
  have idProd : (fun c => ((List.finRange d).map fun t => N t c).prod) = heads.pointSector x q :=
    funext fun c => packet_identity_prod (heads.pointSector x q c)
      ((terminalHead model ⟨x,c⟩).U.panel.sectors.idem _) _ ne
  have value := packetTrace_div (Many.ends (G x)) f B R (List.finRange d) M N weight num den live
  refine value.trans (Finset.prod_congr rfl fun v _ => ?_)
  exact congrArg (fun Z => packetExpectation (Many.ends (G x)) f
    (heads.pointProduct x pop u) v / packetExpectation (Many.ends (G x)) f Z v) idProd

end Holant.Oracle.Modular.TerminalProjectors
