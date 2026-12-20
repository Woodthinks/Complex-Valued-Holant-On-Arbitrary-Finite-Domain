import Holant.ClassicalRouteOptionCoverage
import Holant.ResidueTerminalRouteProduction
import Holant.ResidueTerminalRouteNames
import Holant.ResidueTerminalRouteModels
import Holant.ResidueTerminalAlphabet
import Holant.ClassicalRouteNamedHistory

/-! Every formal route port uses the terminal scan's exact head label
and slot number. The same head numbering is used in both orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors

open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
open Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (p : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "pin" => Many.ends (G x)

omit [(x : X) → Fintype (J x)] in
theorem routeBlockNames_live (s : (model x).model.scan.Selection.Formal)
    (j : ((model x).model.scan.Selection.item s.1).J) :
    p.P ⟨x,(S x).formalWire (routeFormalEnd (model := model) x s)⟩ (p.routeBlockNames x s j) ≠ 0 := by
  rw [routeFormalEnd_wire]
  exact ((p.tag ⟨x,(pin s.1).1⟩).symm
    (((model x).model.placement.viewed.rename s.1).block j)).property

omit [(x : X) → Fintype (J x)] in
theorem routeBlockNames_decode (s : (model x).model.scan.Selection.Formal) (j : Fin d)
    (live : p.P ⟨x,(S x).formalWire (routeFormalEnd (model := model) x s)⟩ j ≠ 0) :
    ∃ a : ((model x).model.scan.Selection.item s.1).J,p.routeBlockNames x s a = j := by
  rw [routeFormalEnd_wire] at live
  let a := ((model x).model.placement.viewed.rename s.1).block.symm
    (p.tag ⟨x,(pin s.1).1⟩ ⟨j,live⟩)
  refine ⟨a,?_⟩
  let w : Data.HeadRequest S := ⟨x,(pin s.1).1⟩
  let h : Cut.Used (p.P w) := ⟨j,live⟩
  exact (congrArg (p.blockNumber w)
    (((model x).model.placement.viewed.rename s.1).block.apply_symm_apply (p.tag w h))).trans
      (p.blockNumber_tag w h)

omit [(x : X) → Fintype (J x)] in
/-- A single same-sector anchor comparison provides both physical to
numerical and numerical to physical anchor coverage. -/
theorem routeAnchor_physical_covers (s : (model x).model.scan.Selection.Formal)
    {C : Type} (rel : C → Oracle.Transfer.Key d (Fintype.card (D × D)) (J x) → Prop)
    (physical : ((model x).model.scan.Selection.item s.1).J → Option C)
    (compare : ∀ a,Option.Rel rel (physical a)
      (Data.routeAnchor p.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x
        (routeFormalEnd (model := model) x s) (p.routeBlockNames x s a))) :
    (∀ j ∈ Data.TerminalAlphabet.labels p.P ⟨x,(S x).formalWire (routeFormalEnd (model := model) x s)⟩,
      ∀ key,Data.routeAnchor p.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x
        (routeFormalEnd (model := model) x s) j = some key →
      ∃ a,Option.Rel rel (physical a) (some key)) ∧
    (∀ a key,physical a = some key → ∃ j ∈
      Data.TerminalAlphabet.labels p.P ⟨x,(S x).formalWire (routeFormalEnd (model := model) x s)⟩,
      Option.Rel rel (some key) (Data.routeAnchor p.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x
        (routeFormalEnd (model := model) x s) j)) := by
  constructor
  · intro j hj key present
    obtain ⟨a,eq⟩ := p.routeBlockNames_decode x s j ((Data.TerminalAlphabet.mem_labels p.P _ j).mp hj)
    refine ⟨a,?_⟩
    have h := compare a
    rw [eq,present] at h
    exact h
  · intro a key present
    refine ⟨p.routeBlockNames x s a,
      (Data.TerminalAlphabet.mem_labels p.P _ _).mpr (p.routeBlockNames_live x s a),?_⟩
    have h := compare a
    rw [present] at h
    exact h

end Holant.Oracle.Modular.TerminalProjectors
