import Holant.MachineRegisteredHeadProduct
import Holant.MachineRegisteredPortTest
import Holant.ScalarCoverProbeVertex

/-! A measured action in the printed word order. Its slot matrices
are unitary. On the complementary positions they are identities;
this makes the diagonal factor of the native row commute with it. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=UniformNormalMenus.bookPalette D b M N) (E:=UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)


open Quadratic Quadratic.Follows Many.Local
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
variable (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)
  (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  {w : ℕ} (bound : Fintype.card D ≤ w)
  (q : heads.PointBlocks x) (u : heads.PointLines x) (v : Fin (G x).vertices)
local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "use₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)
local notation "row₀" => (heads.choiceLocalRow x pick₀ use₀ v)
local notation "op₀" => packetOperator (Many.ends (G x)) (heads.pointProduct x pop u) v


open Pauli.Sites.Selection.Plan.Viewed

local notation "input₀" => (heads.bookInput book x)
local notation "ket₀" => ((W).ketAt input₀ v row₀)
local notation "chart₀" => (Book.packetChart (n₀).placement.slots v row₀)
local notation "test₀" => heads.pointSiteTest x pop bound input₀ q u v
local notation "expect₀" => heads.pointExpectation x pop input₀ q u v


omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem probe_reframe {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (U : ∀ i,Channel.Op (A i)) (iso : ∀ i,(U i)ᴴ * U i = 1)
    (P : ∀ i,Channel.Op (A i)) (unit : ∀ i,(P i)ᴴ * P i = 1) (J : Finset I)
    (blank : ∀ i,i ∉ J → P i = 1) :
    let R := kron U * kron P * (kron U)ᴴ
    Rᴴ * R = 1 ∧ ∀ i j,R i j ≠ 0 → ∀ a,a ∉ J → i a = j a := by
  dsimp only
  constructor
  · have f := kron_iso U iso
    have b := mul_eq_one_comm.mp f
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kron U)ᴴ,f,Matrix.one_mul,← Matrix.mul_assoc (kron P)ᴴ,
      kron_iso P unit,Matrix.one_mul,b]
  · rw [kron_star,kron_mul,kron_mul]
    intro i j live a notin
    have entry := (Finset.prod_ne_zero_iff.mp live) a (Finset.mem_univ a)
    change (U a * P a * (U a)ᴴ) (i a) (j a) ≠ 0 at entry
    rw [blank a notin,Matrix.mul_one,mul_eq_one_comm.mp (iso a),Matrix.one_apply] at entry
    exact Classical.byContradiction fun h => entry (ite_eq_right h)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem face_one {Y Z : Type} [DecidableEq Y] [DecidableEq Z] (b : Bool) (e : Y ≃ Z) :
    faceMove b e (1 : Channel.Op Z) = 1 := by
  ext i j
  change Many.Local.faceAction b (1 : Channel.Op Z) (e i) (e j) = _
  simp [Many.Local.faceAction,Matrix.one_apply,e.injective.eq_iff]

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem face_iso {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (b : Bool) (e : Y ≃ Z) (P : Channel.Op Z) (h : Pᴴ * P = 1) :
    (faceMove b e P)ᴴ * faceMove b e P = 1 := by
  rw [← faceMove_adj,← faceMove_mul,h,face_one]

theorem probeSlots_iso (i : (W).Positions v) :
    (heads.probeSlots x pop bound q u v i)ᴴ * heads.probeSlots x pop bound q u v i = 1 :=
  let cut := heads.localBlockEquiv x v i.1 (row₀ i.1)
  let loc := (Many.ends (G x) ⟨v,i.1⟩).1
  let axis := ((n₀).placement.viewed.rename ⟨v,i.1⟩).axis i.2
  let dest := (terminalHead model ⟨x,loc⟩).U.L
  let tag := heads.tag ⟨x,loc⟩ cut
  @face_iso _ _ (((W).item ⟨v,i.1⟩).L.dim (row₀ i.1) i.2) (dest.dim tag axis)
    (((W).item ⟨v,i.1⟩).L.eq (row₀ i.1) i.2) (dest.eq tag axis)
    (Many.ends (G x) ⟨v,i.1⟩).2 (heads.portCell x v i.1 (row₀ i.1) i.2)
    (heads.headAction x loc cut axis pop u) (heads.headAction_unit x loc cut axis pop u)

theorem probe_book_restriction (aligned : heads.siteAligned x bound q u v) (live : (ket₀) ≠ 0) :
    let T := (chart₀)ᴴ * (op₀) * (chart₀)
    let keep := (W).retainedAt input₀ v row₀
    (op₀) = (chart₀) * T * (chart₀)ᴴ ∧
     Tᴴ * T = 1 ∧ ∀ i j,T i j ≠ 0 → ∀ a,a ∉ keep → i a = j a := by
  let a : Occupied W input₀ v := ⟨row₀,live⟩
  let U := CutProfile.productFrame (rowFrame (n₀).placement.slots v row₀)
  let p := heads.probeSlots x pop bound q u v
  have iso (i : (W).Positions v) :=
    Matrix.mem_unitaryGroup_iff'.mp ((rowFrame (n₀).placement.slots v row₀ i).property)
  have uiso : Uᴴ * U = 1 := kron_iso _ iso
  have eq := heads.probeSlots_expansion x pop bound q u v aligned
  have move : (chart₀)ᴴ * (op₀) * (chart₀) = U * kron p * Uᴴ :=
    Book.packetChart_move (F:=(n₀).placement.slots) a (op₀) (kron p) eq
  dsimp only
  rw [move]
  constructor
  · unfold Book.packetChart
    change (op₀) = ((W).localChart v row₀ * Uᴴ) * _ * ((W).localChart v row₀ * Uᴴ)ᴴ
    rw [eq,Channel.expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,uiso,Matrix.one_mul,← Matrix.mul_assoc Uᴴ,uiso,Matrix.one_mul]
  · refine probe_reframe _ iso _ (heads.probeSlots_iso x pop bound q u v) _ ?_
    intro i off
    exact heads.portAction_blank x v i.1 (row₀ i.1) pop u i.2
      (fun on => off (((W).retained_iff input₀ v row₀ i).mpr (((book x).scaled.hit).mp on)))

end Holant.Oracle.Modular.TerminalProjectors
