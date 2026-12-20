import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ClassicalRouteOptionCoverage
import Holant.ResidueTerminalVisitQuery
import Holant.ResidueTerminalRouteProduction
import Holant.MachineRouteVisitCases
import Holant.ClassicalRouteVisitComparison

/-! Assemble the actual guarded endpoints, compressed-table occupancy and
the pure-column reader into the visit program used by the route panel. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Routing Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)
  (pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
/-- Every numerical key which survives filtering has an actual physical
row with exactly the same independently chosen sector at every port. -/
theorem visitCompiled_present_physical_row (q : Q) (key : Key d box (J q.origin))
    (present : heads.visitCompiled (heads.visitCompressedLive joint) pure selected q = some key) :
    heads.visitActive q ∧ ∃ a : (model q.origin).model.scan.Selection.LabelsAt
      (((S q.origin).formalIncidence q.start).1),
      (heads.visitPhysicalRows q a).val = q.labels := by
  have active : heads.visitOccupied (heads.visitCompressedLive joint) q := by
    by_contra absent
    have h := heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected q absent
    rw [present] at h
    cases h
  exact ⟨active.1,heads.visit_compressed_physical_row joint q active.2⟩

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
/-- The actual port book and physical local labels cover each other as
soon as the same-row physical and numerical options are compared. -/
theorem visitCompiled_physical_covers (x : X) (s t : End ((S x).formalSize d))
    {C : Type} (rel : C → Key d box (J x) → Prop)
    (physical : (model x).model.scan.Selection.LabelsAt (((S x).formalIncidence s).1) → Option C)
    (compare : ∀ a,
      Option.Rel rel (physical a)
        (heads.visitCompiled (heads.visitCompressedLive joint) pure selected
          ⟨x,s,t,(heads.visitPhysicalRows ⟨x,s,t,fun _ => 0⟩ a).val⟩)) :
    (∀ labels ∈ (Data.TerminalAlphabet.visitBook x s).entries,∀ key,
      heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,labels⟩ = some key →
      ∃ a,Option.Rel rel (physical a) (some key)) ∧
    (∀ a key,physical a = some key →
      ∃ labels ∈ (Data.TerminalAlphabet.visitBook x s).entries,
        Option.Rel rel (some key)
          (heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,labels⟩)) := by
  let seed : Q := ⟨x,s,t,fun _ => 0⟩
  let encode := fun a => (heads.visitPhysicalRows seed a).val
  have decode (labels : (S x).I (((S x).formalIncidence s).1) → Fin d)
      (key : Key d box (J x))
      (present : heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,labels⟩ = some key) :
      ∃ a,encode a = labels := by
    obtain ⟨_,a,ha⟩ := heads.visitCompiled_present_physical_row joint pure selected ⟨x,s,t,labels⟩ key present
    exact ⟨a,by simpa [encode,seed,visitPhysicalRows] using ha⟩
  constructor
  · intro labels member key present
    obtain ⟨a,ha⟩ := decode labels key present
    refine ⟨a,?_⟩
    have h := compare a
    change Option.Rel rel (physical a)
      (heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,encode a⟩) at h
    rw [ha,present] at h
    exact h
  · intro a key present
    refine ⟨encode a,(Data.TerminalAlphabet.visitBook x s).complete _,?_⟩
    have h := compare a
    change Option.Rel rel (physical a)
      (heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,encode a⟩) at h
    rw [present] at h
    exact h

end Holant.Oracle.Modular.TerminalProjectors
