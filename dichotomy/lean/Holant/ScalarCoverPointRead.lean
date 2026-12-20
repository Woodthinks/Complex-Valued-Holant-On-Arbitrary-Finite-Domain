import Holant.MachineRegisteredDirectLine
import Holant.MachineTerminalJointWordRead
import Holant.MachineTerminalSlotMap
import Holant.ResidueTerminalRouteGuard
import Holant.MachineRelayCut

/-! A measured projector at a wire head is first read in the physical
alphabet and then restricted to the selected joint slot. Both sides
of the incidence use the same packet ordinals. -/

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
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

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


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
variable (q : Data.HeadRequest (terminalData T G ρ e i₀ z)) (slot : Fin (Fintype.card D))
  (j : Cut.Used (heads.P q))
local notation "grid₀" => (terminalHead model q).U
local notation "frame₀" => (terminalFrame model q)
local notation "count₀" => (heads.pointCount q.1 q.2 slot j.val)
local notation "letter₀" => (ShapeLetter (joint.selectedShape q j.val j.property) slot)
local notation "state₀" => (⟨q,j.property⟩ : JointFrame.Book.Active (fun w => heads.P w j.val))

def pointLine (i : Fin (count₀)) : Channel.Op (D × D) :=
  if h : heads.PointMarked q slot j.val then
    (model q.1).model.scan.Selection.headPacketLine
      (Pauli.Sites.Selection.packets (model q.1).model.placement.charts)
      (heads.pointHead q slot j.val h)
      (Fin.cast (heads.pointCount_marked q.1 q.2 slot j.val h) i)
  else Display.Code.matrixIdentity (E := (grid₀).E) (heads.tag q j)

omit [∀ x,Fintype (J x)] in
theorem pointLine_select (x : X) (k : (S x).C × Fin d)
    (u : Data.TerminalLineAlphabet.LineName heads.P heads.pointCount x k) :
    heads.pointLine ⟨x,k.1⟩ k.2
      ⟨Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ u.1,
        Data.TerminalAlphabet.select_live heads.P ⟨x,k.1⟩ u.1⟩ u.2 =
      heads.directLine x k u := rfl

def pointLeft : Matrix (D × D) ((letter₀) × (letter₀)) (J q.1) :=
  stack ((joint.books j.val).U (state₀)) ((joint.books j.val).V (state₀)) *
    slotEmbedding (A:=ShapeLetter ((joint.books j.val).shape (state₀))) (K:=J q.1) slot

def pointRight : Matrix ((letter₀) × (letter₀)) (D × D) (J q.1) :=
  slotReadback (A:=ShapeLetter ((joint.books j.val).shape (state₀))) (K:=J q.1) slot *
    stack ((joint.books j.val).V (state₀)) ((joint.books j.val).U (state₀))

def pointHolds (i : Fin (count₀)) (Q : Relay.Label D (J q.1)) : Prop :=
  ((frame₀).numeric.pair (frame₀).numeric.dual).Holds (model q.1).model.place (θ q.1).toRingHom
    (Controlled.conj ((frame₀).source.pair (frame₀).source.dual).g (heads.pointLine q slot j i)) Q

/-- A real letter is stored by its finite ordinal. The line order may
be chosen by the reader as long as every measured line occurs once. -/
def pointRead {n r : ℕ} (line : Fin r → Relay.Label (Fin n) (J q.1)) : Prop :=
  ∃ (e : Fin r ≃ Fin (count₀)) (u : Fin n ≃ (letter₀)),
    (∀ z,(u z).val = z.val) ∧
      ∀ i,∃ Q : Relay.Label D (J q.1),heads.pointHolds q slot j (e i) Q ∧
        line i = ((heads.pointRight joint q slot j) * Q * (heads.pointLeft joint q slot j)).submatrix
          (u.prodCongr u) (u.prodCongr u)

omit [∀ x,Fintype (J x)] in
theorem pointRead_of_projectors {n : ℕ} (size : n = max 1
    ((joint.selectedShape q j.val j.property) slot).val)
    (Q : Fin (count₀) → Relay.Label D (J q.1))
    (measured : ∀ i,heads.pointHolds q slot j i (Q i)) :
    heads.pointRead joint q slot j
      (fun i =>
        let u := (finCongr size).prodCongr (finCongr size)
        ((heads.pointRight joint q slot j) * Q i * (heads.pointLeft joint q slot j)).submatrix u u) :=
  ⟨Equiv.refl _,finCongr size,fun _ => rfl,fun i => ⟨Q i,measured i,rfl⟩⟩

end Holant.Oracle.Modular.TerminalProjectors
