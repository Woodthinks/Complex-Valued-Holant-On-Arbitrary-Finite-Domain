import Holant.ResidueTerminalGeometryShape
import Holant.ScalarCoverPointRead
import Holant.ScalarCoverPlaybackHead

/-! At a marked slot the full-alphabet read of a direct line uses
the same packet ordinal as the protected physical row. -/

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



open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
variable (q : Data.HeadRequest (terminalData T G ρ e i₀ z)) (slot : Fin (Fintype.card D))
  (j : Cut.Used (heads.P q))
local notation "grid₀" => (terminalHead model q).U
local notation "frame₀" => (terminalFrame model q)
local notation "count₀" => (heads.pointCount q.1 q.2 slot j.val)
local notation "state₀" => (⟨q,j.property⟩ : JointFrame.Book.Active (fun w => heads.P w j.val))


variable (i : ((terminalHead model q).U).L.I) (marked : ((terminalHead model q).U).Marked (heads.tag q j) i)
local notation "m₀" => (model q.1)
local notation "n₀" => (model q.1).model
local notation "W" => (n₀).scan.Selection
local notation "pin" => (Many.ends (G q.1))
local notation "place₀" => (headAt (pin) q.2)
local notation "number₀" => (slotNumber (model:=model) q i)
local notation "tag₀" => (heads.tag q j)
local notation "point₀" => (⟨(place₀),(tag₀),i⟩ : (W).Point)
local notation "head₀" => (⟨(place₀),⟨⟨(tag₀),i⟩,marked⟩⟩ : (W).MarkedHead)
local notation "packet₀" => ((n₀).placement.packet (point₀) marked)
local notation "register₀" => ((n₀).placement.rowRegister (point₀) marked)
local notation "charts₀" => (Pauli.Sites.Selection.packets (n₀).placement.charts)
local notation "physicalCount" => (heads.pointCount q.1 q.2 (number₀) j.val)

theorem marked_point_head (h : heads.PointMarked q (number₀) j.val) :
    heads.pointHead q (number₀) j.val h = (head₀) := by
  have eq : h.choose_spec.choose = i := (heads.numberedSlots q).injective
    h.choose_spec.choose_spec.1
  exact Sigma.ext rfl (Eq.heq (Subtype.ext (Prod.ext rfl eq)))

variable (active : (((model q.1).model).scan.Selection).hit (((model q.1).model).scan.r.updated ((model q.1).model).scan.adjusted ((model q.1).model).phase) (⟨(headAt (Many.ends (G q.1)) q.2),(heads.tag q j),i⟩ : (((model q.1).model).scan.Selection).Point))

include active in
theorem pointCount_at :
    (physicalCount) = (packet₀).n := by
  have h : heads.PointMarked q (number₀) j.val := ⟨j.property,i,rfl,marked,active⟩
  exact (heads.pointCount_marked q.1 q.2 (number₀) j.val h).trans
    (congrArg (fun t : (W).MarkedHead =>
      ((charts₀) t.1 t.2.val.1 t.2.val.2 t.2.property).n)
      (heads.marked_point_head q j i marked h))

private theorem line_index_transport {Y Z : Type} {n : ℕ} (size : Y → ℕ)
    (line : ∀ y,Fin (size y) → Z) (r : Fin n) {t u : Y} (eq : t = u)
    (a : n = size t) (b : n = size u) : line t (Fin.cast a r) = line u (Fin.cast b r) := by
  subst u
  rfl

theorem pointLine_at (r : Fin (physicalCount)) :
    heads.pointLine q (number₀) j r =
      (W).headPacketLine (charts₀) (head₀) (Fin.cast (heads.pointCount_at q j i marked active) r) := by
  have h : heads.PointMarked q (number₀) j.val := ⟨j.property,i,rfl,marked,active⟩
  let size := fun t : (W).MarkedHead => ((charts₀) t.1 t.2.val.1 t.2.val.2 t.2.property).n
  have eq := line_index_transport size (fun t i => (W).headPacketLine (charts₀) t i) r
    (heads.marked_point_head q j i marked h) (heads.pointCount_marked q.1 q.2 (number₀) j.val h)
    (heads.pointCount_at q j i marked active)
  refine Eq.trans ?_ eq
  unfold pointLine
  exact dite_eq_left h

private theorem same_reduction {Y Z k : Type} [Field k] {ν : Descent.Place k}
    {M : Matrix Y Z ℂ} {U V : Matrix Y Z k} (u : Along ν M U) (v : Along ν M V) : U = V := by
  obtain ⟨A,a,rfl⟩ := u
  obtain ⟨B,b,rfl⟩ := v
  have eq : A = B := by
    apply Matrix.ext
    intro y z
    exact ν.A.subtype_injective (congrArg (fun t : Matrix Y Z ℂ => t y z) (a.trans b.symm))
  rw [eq]

open Channel.Filtration.Controlled Channel.Filtration.ReplayOp
local notation "include₀" => (inc (Ω q.1) (PartialGrid.slot ((n₀).placement.plan.loc q.2) (tag₀)))

theorem pointHolds_at {p : ℕ} [CharP (Ω q.1) p] (large : Fintype.card D < p)
    (r : Fin (physicalCount)) {Q : Relay.Label D (J q.1)}
    (read : heads.pointHolds q (number₀) j r Q)
    (R : Relay.Label ((grid₀).L.T (tag₀) i) (Ω q.1))
    (along : Along (n₀).place ((register₀) (Fin.cast (heads.pointCount_at q j i marked active) r)) R) :
    let U : Matrix D (JointFrame.Word ((grid₀).L.T (tag₀))) (Ω q.1) := (include₀)
    let V := ((m₀).gauge q.2).val * U
    let Z := Uᵀ * ((m₀).gauge q.2).inv
    Q.map (θ q.1).toRingHom =
      (stack V Z * slotEmbedding (A:=(grid₀).L.T (tag₀)) (K:=Ω q.1) i) * R *
        (slotReadback (A:=(grid₀).L.T (tag₀)) (K:=Ω q.1) i * stack Z V) := by
  obtain ⟨B,hB,eq⟩ := read
  rw [heads.pointLine_at q j i marked active r] at hB
  let t := Fin.cast (heads.pointCount_at q j i marked active) r
  have physical := (m₀).playback.head_register_along q.2 (tag₀) i marked t large along
  have same := same_reduction hB physical
  exact eq.trans ((congrArg ((frame₀).numeric.pair (frame₀).numeric.dual).push same).trans
    ((m₀).playback.head_register_push q.2 (tag₀) i (m₀).gauge R))

end Holant.Oracle.Modular.TerminalProjectors
