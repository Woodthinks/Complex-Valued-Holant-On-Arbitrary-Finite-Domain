import Holant.MachineRegisteredPointExpectation

/-! A local test compares only labels of incident edges and checks
a single local expectation. This predicate is defined on every row,
including rows whose sector is dead at a different vertex. -/
set_option autoImplicit false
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



open Data.TerminalLineAlphabet Many.Local Channel.Filtration.Physical
variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  {w : ℕ} (bound : Fintype.card D ≤ w)

def pointSiteTest (f : ∀ v,(ports (G x) v → D) → ℂ)
    (q : heads.PointBlocks x) (u : heads.PointLines x) (v : (S x).W) : Prop :=
  heads.siteAligned x bound q u v ∧
    packetExpectation (Many.ends (G x)) f (heads.pointProduct x pop u) v ≠ 0

omit [∀ x,Fintype (J x)] in
theorem pointAligned_iff_site (q : heads.PointBlocks x) (u : heads.PointLines x) :
    heads.pointAligned x bound q u ↔ ∀ v,heads.siteAligned x bound q u v := by
  constructor
  · exact fun h v i t => h (edge (S x).pin v i,t)
  · rintro h ⟨c,t⟩
    obtain ⟨⟨v,i⟩,eq⟩ := (S x).pin.surjective (c,false)
    have same : edge (S x).pin v i = c := congrArg Prod.fst eq
    subst c
    exact h v i t

omit [∀ x,Fintype (J x)] in
theorem pointSiteTest_local (f : ∀ v,(ports (G x) v → D) → ℂ)
    (q q' : heads.PointBlocks x) (u u' : heads.PointLines x) (v : (S x).W)
    (blocks : ∀ i,q (edge (S x).pin v i) = q' (edge (S x).pin v i))
    (letters : ∀ i t,u (edge (S x).pin v i,t) = u' (edge (S x).pin v i,t)) :
    heads.pointSiteTest x pop bound f q u v ↔ heads.pointSiteTest x pop bound f q' u' v := by
  have eq (i : (S x).I v) : heads.pointProduct x pop u (edge (S x).pin v i) =
      heads.pointProduct x pop u' (edge (S x).pin v i) := by
    unfold pointProduct
    simp only [letters]
  have value :
      packetExpectation (Many.ends (G x)) f (heads.pointProduct x pop u) v =
        packetExpectation (Many.ends (G x)) f (heads.pointProduct x pop u') v := by
    unfold packetExpectation
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
    intro i _
    have same : heads.pointProduct x pop u ((Many.ends (G x)) ⟨v,i⟩).1 =
        heads.pointProduct x pop u' ((Many.ends (G x)) ⟨v,i⟩).1 := eq i
    dsimp only
    rw [same]
  unfold pointSiteTest
  rw [value]
  refine and_congr_left fun _ => ?_
  unfold siteAligned SameSector Data.TerminalAlphabet.chosen
  have same (i : (S x).I v) :
      Data.TerminalAlphabet.selected heads.P (h := bound) x q (edge (S x).pin v i) =
      Data.TerminalAlphabet.selected heads.P (h := bound) x q' (edge (S x).pin v i) :=
    congrArg (Data.TerminalAlphabet.select heads.P ⟨x,edge (S x).pin v i⟩) (blocks i)
  simp only [letters,same]

end Holant.Oracle.Modular.TerminalProjectors
