import Holant.ScalarCoverRegisteredOrder
import Holant.ResidueTerminalJointDegree
import Holant.ResidueTerminalChoiceMate

/-! Every geometric head axis has a canonical formal slot number.
The degree and point tested by the physical layout recover exactly
the selected carrier and incidence. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

abbrev TerminalAxis := AxisWire («W»:=(W)) («pin»:=(pin)) (Ω:=Unit)

def terminalAxisPlace : TerminalAxis (model:=model) x ↪ (S x).C × Fin d :=
  ⟨fun w => (w.1.2,slotNumber (model:=model) ⟨x,w.1.2⟩ w.2),by
    rintro ⟨⟨⟨⟩,c⟩,i⟩ ⟨⟨⟨⟩,c'⟩,j⟩ eq
    have h : c = c' := congrArg Prod.fst eq
    subst c'
    have axis := (terminalHead model ⟨x,c⟩).distinct (congrArg Fin.val (congrArg Prod.snd eq))
    exact congrArg (Sigma.mk (β:=fun e : Unit × Fin (G x).edges =>
      axisAt («W»:=(W)) («pin»:=(pin)) e) ((),c)) axis⟩

def terminalAxisNumber : TerminalAxis (model:=model) x ↪ Fin ((S x).formalSize d) :=
  (terminalAxisPlace (model:=model) x).trans (Data.PhysicalLayout.formalPlaceEquiv (S x) d).symm.toEmbedding

theorem terminalAxisNumber_place (w : TerminalAxis (model:=model) x) :
    Data.PhysicalLayout.formalPlace (S x) (terminalAxisNumber (model:=model) x w) =
      terminalAxisPlace (model:=model) x w :=
  (Data.PhysicalLayout.formalPlaceEquiv (S x) d).apply_symm_apply _

theorem terminalAxisNumber_range (large : ∀ x,d < p x) (i : Fin ((S x).formalSize d)) :
    i ∈ Set.range (terminalAxisNumber (model:=model) x) ↔
      0 < Data.formalJointDegree joint choice live x i := by
  rw [heads.formalJointDegree_actual joint choice live large x i]
  constructor
  · rintro ⟨w,rfl⟩
    rw [terminalAxisNumber_place]
    exact ⟨w.2,rfl⟩
  · rintro ⟨k,number⟩
    let w : TerminalAxis (model:=model) x := ⟨((),(Data.PhysicalLayout.formalPlace (S x) i).1),k⟩
    refine ⟨w,(Data.PhysicalLayout.formalPlaceEquiv (S x) d).injective ?_⟩
    exact (terminalAxisNumber_place (model:=model) x w).trans (Prod.ext rfl number)

theorem terminalAxisNumber_degree [∀ x,CharP (Ω x) (p x)]
    (large : ∀ x,d ^ 2 < p x) (w : TerminalAxis (model:=model) x) :
    Data.formalJointDegree joint choice live x (terminalAxisNumber (model:=model) x w) =
      @Fintype.card _ ((terminalHead model ⟨x,w.1.2⟩).U.L.dim
        (heads.tag ⟨x,w.1.2⟩ ⟨choice x w.1.2,live x w.1.2⟩) w.2) := by
  let i := terminalAxisNumber (model:=model) x w
  have atPlace : ∀ t : (S x).C × Fin d,t = Data.PhysicalLayout.formalPlace (S x) i →
      ∀ k : (terminalHead model ⟨x,t.1⟩).U.L.I,slotNumber (model:=model) ⟨x,t.1⟩ k = t.2 →
      Data.formalJointDegree joint choice live x i =
        Fintype.card ((terminalHead model ⟨x,t.1⟩).U.L.T
          (heads.tag ⟨x,t.1⟩ ⟨choice x t.1,live x t.1⟩) k) := by
    rintro _ rfl k number
    exact heads.formalJointDegree_size joint choice live large x i k number
  exact atPlace _ (terminalAxisNumber_place (model:=model) x w).symm w.2 rfl

variable (edge : Fin (G x).edges → Equiv.Perm Unit)
  {f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ}
  (occ : Unit → ∀ v,Occupied (model x).model.scan.Selection f v)

theorem terminalAxisNumber_end (u : AxisEnds («W»:=(W)) (Ω:=Unit)) :
    let s := (B).axisPin edge u
    (terminalAxisNumber (model:=model) x s.1,s.2) =
      routeFormalEnd (model:=model) x ⟨⟨u.1.2,u.2.1⟩,u.2.2⟩ := by
  rfl

theorem choiceRow_eq_of_labels (v : Fin (G x).vertices) (a₀ : (W).LabelsAt v)
    (label : ∀ i : ports (G x) v, ((B).rename ⟨v,i⟩).block (a₀ i) =
      heads.tag ⟨x,((pin) ⟨v,i⟩).1⟩ ⟨choice x ((pin) ⟨v,i⟩).1,live x ((pin) ⟨v,i⟩).1⟩) :
    a₀ = heads.choiceLocalRow x (choice x) (live x) v := by
  apply (heads.localLabels x v).injective
  apply Subtype.ext
  funext i
  rw [heads.choiceLocalRow_number]
  let a := localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i
  let j : Cut.Used (heads.P a) := ⟨choice x a.2,live x a.2⟩
  change ((heads.tag a).symm (((B).rename ⟨v,i⟩).block (a₀ i))).val = j.val
  exact congrArg Subtype.val ((congrArg (heads.tag a).symm (label i)).trans
    ((heads.tag a).symm_apply_apply j))

variable (row : ∀ v,(occ () v).val = heads.choiceLocalRow x (choice x) (live x) v)

include row in
theorem encodePoint_axis (s : TerminalAxis (model:=model) x × Bool) :
    heads.encodePoint x ((B).axisEndPoint edge occ s) =
      heads.choicePoint x (choice x) (terminalAxisNumber (model:=model) x s.1,s.2) := by
  obtain ⟨u,rfl⟩ := ((B).axisPin edge).surjective s
  rw [terminalAxisNumber_end (model:=model) x edge u]
  change heads.encodePoint x (axisPoint occ (((B).axisPin edge).symm ((B).axisPin edge u))) = _
  rw [Equiv.symm_apply_apply]
  rcases u with ⟨⟨⟨⟩,v⟩,i,j⟩
  apply Prod.ext
  · rfl
  · change heads.routeBlockNames x ⟨⟨v,i⟩,j⟩ ((occ () v).val i) =
      choice x ((S x).formalWire (routeFormalEnd (model:=model) x ⟨⟨v,i⟩,j⟩))
    rw [routeFormalEnd_wire,← heads.localLabels_number x v (occ () v).val i j,row]
    exact heads.choiceLocalRow_number x (choice x) (live x) v i

include row in
theorem axisRetained_iff_choiceHit (w : TerminalAxis (model:=model) x) :
    (B).axisRetained edge occ w ↔
      heads.choiceHit x (choice x) f (terminalAxisNumber (model:=model) x w,false) := by
  have matchPoint := heads.encodePoint_axis choice live x edge occ row (w,false)
  constructor
  · exact fun hit => ⟨_,matchPoint,hit⟩
  · rintro ⟨u,point,hit⟩
    have same := heads.encodePoint_injective x (point.trans matchPoint.symm)
    subst u
    exact hit

end Holant.Oracle.Modular.TerminalProjectors
