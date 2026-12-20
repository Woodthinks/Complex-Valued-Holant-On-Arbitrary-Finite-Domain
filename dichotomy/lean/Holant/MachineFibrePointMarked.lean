import Holant.MachineRegisteredDirectLine
import Holant.ResidueTerminalChoiceHitRead
import Holant.ClassicalRouteRegisteredPhase

/-! Registration at a formal head is the physical reachability predicate
tested with a constant letter. Unused letters and padding slots have no
physical preimage and therefore fail this test. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart Pauli Pauli.Sites.Selection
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

variable (x : X) (c : ((terminalData T G ρ e i₀ z) x).C)
local notation "pin" => Many.ends (G x)


omit [∀ x,Fintype (J x)] in
theorem encodePoint_head (j : (terminalHead model ⟨x,c⟩).U.J)
    (i : (terminalHead model ⟨x,c⟩).U.L.I) :
    heads.encodePoint x ⟨headAt (pin) c,j,i⟩ =
      ((finProdFinEquiv ((S x).wires.order c,slotNumber (model := model) ⟨x,c⟩ i),false),
        heads.blockNumber ⟨x,c⟩ j) := by
  let p := headAt (pin) c
  have head : pin p = (c,false) := (pin).apply_symm_apply _
  have pos : (pin p).1 = c := congrArg Prod.fst head
  have side : (pin p).2 = false := congrArg Prod.snd head
  have slot : ∀ (u : (S x).C) (_ : u = c)
      (a : (terminalHead model ⟨x,u⟩).U.L.I), HEq a i →
      slotNumber (model := model) ⟨x,u⟩ a = slotNumber (model := model) ⟨x,c⟩ i := by
    rintro _ rfl a same
    rw [eq_of_heq same]
  have block : ∀ (u : (S x).C) (_ : u = c)
      (a : (terminalHead model ⟨x,u⟩).U.J), HEq a j →
      heads.blockNumber ⟨x,u⟩ a = heads.blockNumber ⟨x,c⟩ j := by
    rintro _ rfl a same
    rw [eq_of_heq same]
  refine Prod.ext (Prod.ext (congrArg finProdFinEquiv (Prod.ext ?_ ?_)) side) ?_
  · exact congrArg (S x).wires.order pos
  · exact slot _ pos _ (((model x).model.placement.viewed.rename p).on_axis i)
  · exact block _ pos _ (((model x).model.placement.viewed.rename p).on_block j)

omit [∀ x,Fintype (J x)] in
theorem pointMarked_iff_hit (s j : Fin d) :
    heads.PointMarked ⟨x,c⟩ s j ↔ heads.choiceHit x (fun _ => j)
      ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase)
      (finProdFinEquiv ((S x).wires.order c,s),false) := by
  constructor
  · rintro ⟨h,i,rfl,_,hit⟩
    refine ⟨⟨headAt (pin) c,heads.tag ⟨x,c⟩ ⟨j,h⟩,i⟩,?_,hit⟩
    rw [heads.encodePoint_head,heads.blockNumber_tag]
    rfl
  · rintro ⟨⟨p,a,i⟩,eq,hit⟩
    have port := congrArg (S x).formalIncidence (congrArg Prod.fst eq)
    change (S x).formalIncidence (routeFormalEnd (model := model) x ⟨p,i⟩) =
      (S x).formalIncidence (finProdFinEquiv ((S x).wires.order c,s),false) at port
    rw [routeFormalEnd_incidence,Data.formalIncidence,Data.formalWire,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply] at port
    change p = headAt (pin) c at port
    subst p
    have marked := (heads.encodePoint_head x c a i).symm.trans eq
    have slot : slotNumber (model := model) ⟨x,c⟩ i = s :=
      congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.fst (congrArg Prod.fst marked)))
    have index : heads.blockNumber ⟨x,c⟩ a = j := congrArg Prod.snd marked
    let u := (heads.tag ⟨x,c⟩).symm a
    have name : heads.tag ⟨x,c⟩ u = a := (heads.tag ⟨x,c⟩).apply_symm_apply _
    have num : u.val = j := (heads.blockNumber_tag ⟨x,c⟩ u).symm.trans
      ((congrArg (heads.blockNumber ⟨x,c⟩) name).trans index)
    rw [← num]
    refine ⟨u.property,i,slot,?_⟩
    change (terminalHead model ⟨x,c⟩).U.Marked (heads.tag ⟨x,c⟩ u) i ∧
      (model x).model.scan.Selection.hit ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase)
        ⟨headAt (pin) c,heads.tag ⟨x,c⟩ u,i⟩
    rw [name]
    exact ⟨hit_witnessed (model x).model.restart.valid ((model x).model.scan.flat (model x).model.phase) _ hit,hit⟩

end Holant.Oracle.Modular.TerminalProjectors
