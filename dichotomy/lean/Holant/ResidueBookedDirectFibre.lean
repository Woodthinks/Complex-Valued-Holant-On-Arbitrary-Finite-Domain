import Holant.ClassicalCatalogRelabel
import Holant.MachineRegisteredDirectLine

/-! A physical line catalogue can be indexed by the actual sector
and the position inside its packet. The resulting copy gate is the
same operator, including for sectors of cardinality one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Display
open Matrix Cook.Directed Channel
open scoped Classical
variable {C D X I B L : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype X] [Fintype I] [Fintype L]
  {P : Placement C D X} {lines : L → Op X}

/-- Each sector accounts for exactly the names in its own fibre. -/
theorem Code.reindex_fibres (copy : Code S P lines) (tag : L → B) (index : I ≃ B)
    {N : I → Type} [∀ i,Fintype (N i)] (out : (Σ i,N i) → Op X)
    (matched : ∀ i,∃ e : N i ≃ {s : L // tag s = index i},
      ∀ j,out ⟨i,j⟩ = lines (e j).val) :
    Code S P out := by
  choose e he using matched
  let f : (Σ i,N i) → L := fun z => (e z.1 z.2).val
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,m⟩ h
    have eq : i = k := index.injective
      ((e i j).property.symm.trans ((congrArg tag h).trans (e k m).property))
    subst k
    exact congrArg (Sigma.mk i) ((e i).injective (Subtype.ext h))
  have onto : Function.Surjective f := by
    intro s
    obtain ⟨i,hi⟩ := index.surjective (tag s)
    obtain ⟨j,eq⟩ := (e i).surjective ⟨s,hi.symm⟩
    exact ⟨⟨i,j⟩,congrArg Subtype.val eq⟩
  let r := Equiv.ofBijective f ⟨inj,onto⟩
  have eq : out = lines ∘ r := funext (fun z => he z.1 z.2)
  rw [eq]
  exact copy.rename r

end Holant.Pauli.Display

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical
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

local notation "Q" => Data.TerminalAlphabet.select
local notation "B" => Data.TerminalLineAlphabet.BlockLetter

omit [∀ x,Fintype (J x)] in
theorem directCode_unmarked (x : X) (k : (S x).C × Fin d)
    (absent : ∀ i : B heads.P x k,¬heads.PointMarked ⟨x,k.1⟩ k.2
      (Q heads.P ⟨x,k.1⟩ i)) :
    Display.Code (model x).model.restart.pool
      (Pauli.Physical.matrices ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)))
      (heads.directLine x k) := by
  let U := (terminalHead model ⟨x,k.1⟩).U
  let P := (model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)
  have base : Display.Code (model x).model.restart.pool P U.E :=
    ⟨U.panel.sectors,U.panel.gate⟩
  refine (base.matrixIdentity_code (model x).model.restart.valid).reindex_fibres
    id (heads.selectedTag ⟨x,k.1⟩) (heads.directLine x k) ?_
  intro i
  let b := heads.selectedTag ⟨x,k.1⟩ i
  let a := Q heads.P ⟨x,k.1⟩ i
  have one : heads.pointCount x k.1 k.2 a = 1 := heads.pointCount_unmarked x k.1 k.2 a (absent i)
  let r : Fin (heads.pointCount x k.1 k.2 a) ≃ {s : U.J // id s = b} :=
    { toFun := fun _ => ⟨b,rfl⟩
      invFun := fun _ => ⟨0,by omega⟩
      left_inv := fun z => Fin.ext (by omega)
      right_inv := fun z => Subtype.ext z.property.symm }
  refine ⟨r,fun j => ?_⟩
  simp only [directLine,dite_eq_right (absent i)]
  rfl

end Holant.Oracle.Modular.TerminalProjectors
