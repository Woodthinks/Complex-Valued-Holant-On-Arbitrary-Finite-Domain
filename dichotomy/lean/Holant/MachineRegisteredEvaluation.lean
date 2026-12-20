import Holant.MachineRegisteredSiteTest

/-! A line value over the place must have both the local support and the
complex product as its lift. This interface also records how the node
order used by the numerical decoder returns to physical vertices. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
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


open Oracle.Routing ClassicalSum Data.TerminalLineAlphabet Many.Local Channel.Filtration.Physical
attribute [local instance] Pauli.Route.sumFintype

variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

variable (line : heads.PointOrder x) {w : ℕ} (bound : Fintype.card D ≤ w)
  (f : ∀ v,(ports (G x) v → D) → ℂ)
  (q : heads.PointBlocks x) (u : heads.PointLines x)
local notation "rot₀" => (heads.permuteRow x pop line u)
local notation "ν" => (model x).model.place

def EvaluatesLine (value : Ω x) : Prop :=
  (value ≠ 0 ↔ ∀ v,heads.pointSiteTest x pop bound f q rot₀ v) ∧
  (heads.pointAligned x bound q u → ∃ a : (ν).A,
    (ν).A.subtype a = heads.pointRatio x pop f q rot₀ ∧ (ν).reduce a = value)

omit [(x : X) → Fintype (J x)] in
theorem pointTests_aligned (tests : ∀ v,heads.pointSiteTest x pop bound f q rot₀ v) :
    heads.pointAligned x bound q u :=
  (heads.pointAligned_permute x pop line bound q u).mp
    ((heads.pointAligned_iff_site x bound q rot₀).mpr fun v => (tests v).1)

omit [(x : X) → Fintype (J x)] in
theorem evaluatesLine_misaligned (wrong : ¬ heads.pointAligned x bound q u) :
    heads.EvaluatesLine x pop line bound f q u 0 := by
  refine ⟨⟨fun h => (h rfl).elim,fun tests => ?_⟩,fun h => (wrong h).elim⟩
  exact (wrong (heads.pointTests_aligned x pop line bound f q u tests)).elim

omit [(x : X) → Fintype (J x)] in
theorem evaluatesLine_product (aligned : heads.pointAligned x bound q u)
    {L' : Type} [Field L'] (φ : L' →+* Ω x) (value : L')
    (localProduct : ∃ a : (ν).A,
      (ν).A.subtype a = ∏ v,heads.pointExpectation x pop f q rot₀ ((S x).nodes.order.symm v) ∧
      (ν).reduce a = φ value ∧
      (value ≠ 0 ↔ ∀ v,heads.pointSiteTest x pop bound f q rot₀ ((S x).nodes.order.symm v))) :
    heads.EvaluatesLine x pop line bound f q u (φ value) := by
  obtain ⟨a,ha,red,support⟩ := localProduct
  have same := (heads.pointAligned_permute x pop line bound q u).mpr aligned
  refine ⟨?_,fun _ => ⟨a,?_,red⟩⟩
  · rw [map_ne_zero φ,support]
    exact (S x).nodes.order.symm.surjective.forall.symm
  · rw [heads.pointRatio_product x pop bound q rot₀ f same]
    exact ha.trans ((S x).nodes.order.symm.prod_comp (heads.pointExpectation x pop f q rot₀))

omit [(x : X) → Fintype (J x)] in
theorem evaluatesLine_zero {value : Ω x}
    (test : heads.EvaluatesLine x pop line bound f q u value)
    (wrong : ¬ heads.pointAligned x bound q u) : value = 0 := by
  by_contra ne
  exact wrong (heads.pointTests_aligned x pop line bound f q u (test.1.mp ne))

end Holant.Oracle.Modular.TerminalProjectors
