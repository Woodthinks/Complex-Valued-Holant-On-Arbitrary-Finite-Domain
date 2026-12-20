import Holant.MachineRegisteredDirectMarginal
import Holant.MachineFibrePointCount
import Holant.MachineRegisteredPacketAccess
import Holant.ScalarCoverChoiceLayout
import Holant.MachineFibreChoicePullback
import Holant.ScalarCoverTerminalLayout

/-! The measured slots are precisely the registered places. Off the
register the identity line is the unique code of the selected sector. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3100000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)
local notation "layout₀" => (heads.activeLayout bound joint book square)

open Data.PhysicalLayout

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))

theorem active_slot_hit (q : A) (k : (S (base q)).C × Fin d) :
    let i := (formalPlaceEquiv (S (base q)) d).symm k
    heads.choiceHit (base q) (pick q) (heads.bookInput book (base q)) (i,false) ↔
      heads.PointMarked ⟨base q,k.1⟩ k.2 (pick q k.1) := by
  let i := (formalPlaceEquiv (S (base q)) d).symm k
  have coord : formalPlace (S (base q)) i = k :=
    (formalPlaceEquiv (S (base q)) d).apply_symm_apply _
  have wire : (S (base q)).formalWire (i,false) = k.1 := congrArg Prod.fst coord
  have same : heads.choicePoint (base q) (pick q) (i,false) =
      heads.choicePoint (base q) (fun _ => pick q k.1) (i,false) :=
    Prod.ext rfl (congrArg (pick q) wire)
  rw [heads.pointMarked_iff_hit]
  constructor
  · rintro ⟨u,h,hit⟩
    exact ⟨u,h.trans same,(book (base q)).scaled.hit.mpr hit⟩
  · rintro ⟨u,h,hit⟩
    exact ⟨u,h.trans same.symm,(book (base q)).scaled.hit.mp hit⟩

local notation "large₀" => (fun z : A =>
  (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base z)))

local notation "degree₁" => ((proj₀).choiceFormalDegree (joint₀) pick actual₀)
local notation "index₁" => (fun (q : A) (k : (S (base q)).C × Fin d) =>
  (formalPlaceEquiv (S (base q)) d).symm k)

set_option backward.isDefEq.respectTransparency true in
private abbrev activeRetainedAt (q : A) (i : Fin ((S (base q)).formalSize d)) :=
  (proj₀).choiceJointLayout_retained (p := fun q : A => p (base q))
    (joint₀) pick actual₀ q (large₀)
    ((proj₀).bookInput books₀) ((proj₀).bookInput_flat books₀)
    (heads.active_occupied bound joint book square) i

/-- Reindexing a choice does not change which physical end was hit. -/
private theorem active_hit_original (q : A) (s : Data.FormalEnd (S (base q)) d) :
    (proj₀).choiceHit q (pick q) ((proj₀).bookInput books₀ q) s ↔
      heads.choiceHit (base q) (pick q) (heads.bookInput book (base q)) s :=
  heads.pull_choiceHit base (heads.activeOrigin bound joint) q (pick q)
    (heads.bookInput book (base q)) s

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 50000 in
theorem active_retained (q : A) (i : Fin ((S (base q)).formalSize d)) :
    ((layout₀) q).retained i ↔ 0 < degree₁ q i ∧
      heads.choiceHit (base q) (pick q) (heads.bookInput book (base q)) (i,false) :=
  (heads.activeRetainedAt bound joint book square q i).trans
    (and_congr Iff.rfl (heads.active_hit_original bound joint book q (i,false)))

set_option maxHeartbeats 50000 in
theorem active_slot_degree (q : A) (k : (S (base q)).C × Fin d) :
    degree₁ q (index₁ q k) =
      (joint.selectedShape ⟨base q,k.1⟩ (pick q k.1) (actual₀ q k.1) k.2).val :=
  congrArg (fun place : (S (base q)).C × Fin d => (joint.selectedShape ⟨base q,place.1⟩
    (pick q place.1) (actual₀ q place.1) place.2).val)
    ((formalPlaceEquiv (S (base q)) d).apply_symm_apply k)

include square in
set_option maxHeartbeats 50000 in
theorem active_marked_positive (q : A) (k : (S (base q)).C × Fin d)
    (h : heads.PointMarked ⟨base q,k.1⟩ k.2 (pick q k.1)) :
    0 < degree₁ q (index₁ q k) := by
  have nonempty := heads.pointCount_positive (base q) k.1 k.2 (pick q k.1)
  have degree := heads.active_slot_degree bound joint q k
  have same : heads.pointCount (base q) k.1 k.2 (pick q k.1) = (degree₁ q (index₁ q k)) ^ 2 :=
    (heads.pointCount_marked_shape joint square (base q) k.1 k.2 (pick q k.1) h).trans
      (congrArg (fun i : ℕ => i ^ 2) degree.symm)
  exact Nat.pos_of_ne_zero fun hz =>
    (ne_of_gt nonempty) (same.trans ((congrArg (fun r : ℕ => r ^ 2) hz).trans (zero_pow (by decide : 2 ≠ 0))))

set_option maxHeartbeats 50000 in
theorem active_registered_iff (q : A) (k : (S (base q)).C × Fin d) :
    k ∈ Set.range (((layout₀) q).registeredPlaceCast rfl) ↔
      heads.PointMarked ⟨base q,k.1⟩ k.2 (pick q k.1) := by
  have hit := heads.active_slot_hit bound joint book q k
  have reg := heads.active_retained bound joint book square q (index₁ q k)
  refine (((layout₀) q).registeredPlaceCast_range rfl k).trans
    ((((layout₀) q).registeredPlaceEmbedding_range k).trans (reg.trans ?_))
  exact ⟨fun h => hit.mp h.2,fun h => ⟨heads.active_marked_positive bound joint square q k h,hit.mpr h⟩⟩

theorem active_count_outside (q : A) (k : (S (base q)).C × Fin d)
    (absent : k ∉ Set.range (((layout₀) q).registeredPlaceCast rfl)) :
    heads.pointCount (base q) k.1 k.2 (pick q k.1) = 1 :=
  heads.pointCount_unmarked _ _ _ _
    (fun h => absent ((heads.active_registered_iff bound joint book square q k).mpr h))

end Holant.Oracle.Modular.TerminalProjectors
