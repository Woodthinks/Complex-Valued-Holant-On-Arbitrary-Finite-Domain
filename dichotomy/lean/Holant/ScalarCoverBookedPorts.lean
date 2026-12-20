import Holant.ScalarCoverBookedGeometry
import Holant.ScalarCoverPortOrder
import Holant.ScalarCoverSiteEnds

/-! The local register and pair lists reconstructed from the tested
physical ends are permutations of the retained and pure positions of
the occupied row. The pure list also records the orientation of each
factor in the solver's ordering. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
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

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout
local notation "num" => (terminalAxisNumber (model:=model) x)

theorem booked_position_kept (u : Fin (G x).vertices) (i : (W).Positions u) :
    i ∈ retained s.occupation ((),u) ↔ (lo).retained (siteEnd (model:=model) x u i).1 := by
  have kept := (B).axisRetained_row (sheet) s.occupation s.compatible
    (model x).model.restart.aligned ((),u) i
  exact kept.symm.trans (heads.terminalAxis_kept joint choice live x large (input) (flat) occupied
    (sheet) s.occupation (heads.bookedSector_row book choice live x s)
    ((B).axisPin (sheet) ⟨((),u),i⟩).1)

theorem booked_position_pure (u : Fin (G x).vertices) (i : (W).Positions u) :
    i ∉ retained s.occupation ((),u) ↔ (lo).pure (siteEnd (model:=model) x u i).1 := by
  have kept := (B).axisRetained_row (sheet) s.occupation s.compatible
    (model x).model.restart.aligned ((),u) i
  exact (not_congr kept.symm).trans (heads.terminalAxis_pure joint choice live x large (input) (flat)
    occupied (sheet) s.occupation (heads.bookedSector_row book choice live x s)
    ((B).axisPin (sheet) ⟨((),u),i⟩).1)

theorem booked_position_join (u : Fin (G x).vertices) {i j : (W).Positions u}
    (linked : (s.blocks ((),u)).ready.Bond i j) (outside : i ∉ retained s.occupation ((),u)) :
    (lo).join (siteEnd (model:=model) x u i) = siteEnd (model:=model) x u j := by
  let r := (s.occupation () u).val
  have row := heads.bookedSector_row book choice live x s u
  have paired := heads.siteEnd_bond choice live x u r row (s.blocks ((),u)).ready linked
  have absent : ¬heads.choiceHit x (choice x) ((input) x) (siteEnd (model:=model) x u i) :=
    fun hit => outside ((heads.siteEnd_choiceHit choice live x u r row i).mp hit)
  let L₀ := heads.choiceJointLayout joint choice live large (input) (flat) occupied x
  exact L₀.mate_eq_of_bond ⟨paired,absent,
    fun hit => absent ((heads.choiceEdge_hit x (choice x) ((input) x) paired).mpr hit)⟩

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)
local notation "tip₀" => (siteEnd (model:=model) x (site₀))
local notation "block₀" => (s.blocks (u₀))
local notation "keep₀" => (retained s.occupation (u₀))
local notation "pairs₀" => ((block₀).ready.LeftOut (keep₀))
local notation "tips₀" => (fun (j : (pairs₀)) (side : Bool) =>
  (tip₀) ((block₀).ready.tip j.val side))

def bookedRegisterPortOrder :
    (lo).RegisterPortOrder v (fun i : (keep₀) => (tip₀) i.val) := by
  refine (lo).registerPortOrder v (fun i : (keep₀) => (tip₀) i.val)
    (fun _ _ eq => Subtype.ext (siteEnd_injective (model:=model) x (site₀) eq)) ?_ ?_ ?_
  · exact fun i =>
      (heads.booked_position_kept joint book choice live x large occupied s (site₀) i.val).mp i.property
  · exact fun i => siteEnd_owner (model:=model) x (site₀) i.val
  · intro t keep owner
    obtain ⟨i,hi⟩ := heads.siteEnd_of_degree joint choice live x (site₀) large t
      ((lo).retained_pos t.1 keep) owner
    have kept := (heads.booked_position_kept joint book choice live x large occupied s (site₀) i).mpr
      (by rw [hi]; exact keep)
    exact ⟨⟨i,kept⟩,hi⟩

set_option maxHeartbeats 690000 in
def bookedPurePortOrder : (lo).PurePortOrder v (tips₀) := by
  let outside := (W).compatibleSet ((input) x) (site₀) (s.occupation () (site₀)).val (block₀).ready
  have free (j : (pairs₀)) (side : Bool) : (block₀).ready.tip j.val side ∉ (keep₀) :=
    Finset.mem_compl.mp (outside.endAt j side).property
  refine (lo).purePortOrder v (tips₀) ?_ ?_ ?_ ?_ ?_
  · intro i j b c eq
    have same := siteEnd_injective (model:=model) x (site₀) eq
    exact Subtype.ext ((block₀).ready.tips same).1
  · exact fun i b => (heads.booked_position_pure joint book choice live x large occupied s
      (site₀) _).mp (free i b)
  · exact fun _ _ => siteEnd_owner (model:=model) x (site₀) _
  · exact fun i b => heads.booked_position_join joint book choice live x large occupied s
      (site₀) ((block₀).ready.linked i.val b) (free i b)
  · intro t pure owner
    have positive := ((heads.choiceJointLayout_pure joint choice live x large (input) (flat)
      occupied t.1).mp pure).1
    refine Exists.elim (heads.siteEnd_of_degree joint choice live x (site₀) large t positive owner) fun i hi => ?_
    have unkept := (heads.booked_position_pure joint book choice live x large occupied s
      (site₀) i).mpr (by rw [hi]; exact pure)
    refine Exists.elim (outside.outside.surjective ⟨i,Finset.mem_compl.mpr unkept⟩) fun jb hj => ?_
    exact ⟨jb.1,jb.2,(congrArg (tip₀) (congrArg Subtype.val hj)).trans hi⟩

end Holant.Oracle.Modular.TerminalProjectors
