import Holant.ResidueTerminalJointDegree
import Holant.ResidueTerminalPhysicalBond

/-! Every endpoint of an actual physical bond is a positive-degree
formal slot in the same selected joint terminal frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart
  Oracle.Tour Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (large : ∀ x,(Fintype.card D) < p x)

include large in
omit [(x : X) → Fintype (J x)] in
theorem physical_point_degree_positive (x : X) (u : (model x).model.scan.Selection.Point) :
    0 < Data.formalJointDegree joint choice live x (heads.encodePoint x u).1.1 := by
  let formal : (model x).model.scan.Selection.Formal := ⟨u.1,u.2.2⟩
  let wire := (Many.ends (G x) formal.1).1
  let head : Data.HeadRequest S := ⟨x,wire⟩
  let k := ((model x).model.placement.viewed.rename formal.1).axis formal.2
  have place : Data.PhysicalLayout.formalPlace (S x) (heads.encodePoint x u).1.1 =
      (wire,slotNumber (model := model) head k) := by
    apply Prod.ext
    · have h := routeFormalEnd_wire (model := model) x formal
      simpa [encodePoint,formal,wire,Data.PhysicalLayout.formalPlace,Data.formalWire] using h
    · have h := routeFormalEnd_slot (model := model) x formal
      simpa [encodePoint,formal,wire,head,k,Data.PhysicalLayout.formalPlace,Data.formalSlot] using h
  apply (heads.formalJointDegree_actual joint choice live large x _).mpr
  rw [place]
  exact ⟨k,rfl⟩

include large in
omit [(x : X) → Fintype (J x)] in
theorem choiceEdge_degree_positive (x : X)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    {s t : Data.FormalEnd (S x) d} (edge : heads.choiceEdge x (choice x) f s t) :
    0 < Data.formalJointDegree joint choice live x s.1 := by
  obtain ⟨u,v,source,target,bond⟩ := edge
  have endEq : (heads.encodePoint x u).1 = s := congrArg Prod.fst source
  rw [← congrArg Prod.fst endEq]
  exact heads.physical_point_degree_positive joint choice live large x u

end Holant.Oracle.Modular.TerminalProjectors
