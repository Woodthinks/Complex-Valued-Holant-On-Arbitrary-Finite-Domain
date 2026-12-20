import Holant.MachineFibreShapePacket
import Holant.ScalarCoverPointPanel

/-! The local ordinal in a measured projector panel is unchanged by
restriction to its joint slot. Its physical meaning is supplied by the
panel permutation, which is only used in the correctness argument. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
open Oracle.Chart.JointFrame
variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot) (panel : heads.PointPanel)

local notation "Head" => Data.HeadRequest S


def pointPacketLine (q : Head) (t : Fin d) (j : Cut.Used (heads.P q))
    {n : ℕ} (size : n = max 1 ((joint.selectedShape q j.val j.property) t).val)
    (i : Fin (heads.pointCount q.1 q.2 t j.val)) : Relay.Label (Fin n) (J q.1) :=
  let u := (finCongr size).prodCongr (finCongr size)
  (joint.selectedPacket q j.val j.property t (panel.Q q t j i)).submatrix u u

omit [∀ x,Fintype (J x)] in
theorem pointPacketLine_correct (q : Head) (t : Fin d) (j : Cut.Used (heads.P q))
    {n : ℕ} (size : n = max 1 ((joint.selectedShape q j.val j.property) t).val) :
    heads.pointRead joint q t j (heads.pointPacketLine joint panel q t j size) :=
  ⟨panel.line q.1 q.2 t j.val,finCongr size,fun _ => rfl,
    fun i => ⟨panel.Q q t j i,panel.holds q t j i,rfl⟩⟩

omit [∀ x,Fintype (J x)] in
theorem pointPacketLine_pack (q : Head) (t : Fin d) (j : Cut.Used (heads.P q))
    {n : ℕ} (size : n = max 1 ((joint.selectedShape q j.val j.property) t).val)
    (width : Fintype.card (Fin n) ≤ d) (i : Fin (heads.pointCount q.1 q.2 t j.val)) :
    Propagation.pack width (heads.pointPacketLine joint panel q t j size i) =
      Propagation.pack (shapePacket_width (joint.selectedShape q j.val j.property) t)
        (joint.selectedPacket q j.val j.property t (panel.Q q t j i)) := by
  subst n
  rfl

variable {Y : Type} {code : Y → Oracle.Word}

omit [∀ x,Fintype (J x)] in
theorem pointPanel_read (r : Y → Head) (t : Y → Fin d)
    (j : ∀ y,Cut.Used (heads.P (r y)))
    (i : ∀ y,Fin (heads.pointCount (r y).1 (r y).2 (t y) (j y).val))
    (hr : Computes code (fun y => (Data.wireIndex S).inspect enc (r y))) (ht : Tests code t)
    (hj : Tests code (fun y => (j y).val)) (hi : Counts code (fun y => (i y).val)) :
    MatRead code (l.pull (fun y => (r y).1)) (fun y => panel.Q (r y) (t y) (j y) (i y)) := by
  intro u v
  apply ht.casesOn
  intro s
  let a : {y // t y = s} → Y := Subtype.val
  let idx (z : {y // t y = s}) : Fin (heads.pointCount (r z.val).1 (r z.val).2 s (j z.val).val) :=
    Fin.cast (congrArg (fun k => heads.pointCount (r z.val).1 (r z.val).2 k (j z.val).val)
      z.property) (i z.val)
  refine (panel.read (r ∘ a) s (fun z => j z.val) idx (hr.read a (.identity _))
    (hj.read a (.identity _)) (hi.read a (.identity _)) u v).cong ?_
  rintro ⟨y,rfl⟩
  rfl

omit [∀ x,Fintype (J x)] in
theorem pointPacketLine_read (ops : l.RingOps false (fun _ => True) enc)
    (r : Y → Head) (t : Y → Fin d) (j : ∀ y,Cut.Used (heads.P (r y)))
    {n : Y → ℕ}
    (size : ∀ y,n y = max 1 ((joint.selectedShape (r y) (j y).val (j y).property) (t y)).val)
    (width : ∀ y,Fintype.card (Fin (n y)) ≤ d)
    (i : ∀ y,Fin (heads.pointCount (r y).1 (r y).2 (t y) (j y).val))
    (hr : Computes code (fun y => (Data.wireIndex S).inspect enc (r y))) (ht : Tests code t)
    (hj : Tests code (fun y => (j y).val)) (hi : Counts code (fun y => (i y).val)) :
    MatRead code (l.pull (fun y => (r y).1)) (fun y =>
      Propagation.pack (width y) (heads.pointPacketLine joint panel (r y) (t y) (j y) (size y) (i y))) := by
  have read := heads.pointPanel_read panel r t j i hr ht hj hi
  have packed := joint.selectedPacket_read (ops.read Sigma.fst (Data.wireIndex S).origin) r
    (fun y => (j y).val) (fun y => (j y).property) t hr hj ht read
  intro u v
  exact (packed u v).cong fun y => congrFun (congrFun
    (heads.pointPacketLine_pack joint panel (r y) (t y) (j y) (size y) (width y) (i y)).symm u) v

end Holant.Oracle.Modular.TerminalProjectors
