import Holant.ResidueTerminalVisitBranchBond
import Holant.ResidueTerminalVisitBranchAxes

/-! Select the two constant endpoint axes inside each finite branch and
reassemble the actual machine bond predicate on all visit requests. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance numericalAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

def canonicalBond (q : Input heads joint t) : Prop := by
  let first : Input heads joint t := q
  let i := sourceAxis heads joint t first
  let j := targetAxis heads joint t first
  exact if h : Nonempty (Letter (D := D) t i ≃ Letter (D := D) t j) then
    shapeBond heads joint t i j (axes_ne heads joint t first) (Classical.choice h) q
  else False

omit [(x : X) → Fintype (J x)] in
theorem canonicalBond_at (q : Input heads joint t) (i j : Axis (D := D) t)
    (hi : sourceAxis heads joint t q = i) (hj : targetAxis heads joint t q = j) (hne : i ≠ j) :
    (if h : Nonempty (Letter (D := D) t i ≃ Letter (D := D) t j) then
       shapeBond heads joint t i j hne (Classical.choice h) q else False) ↔
         canonicalBond heads joint t q := by
  subst i
  subst j
  rfl

omit [(x : X) → Fintype (J x)] in
theorem canonical_bond_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l) :
    Tests (fun q : Input heads joint t => code q.val.val.val) (canonicalBond heads joint t) := by
  by_cases inhabited : Nonempty (Input heads joint t)
  · let first := Classical.choice inhabited
    let i := sourceAxis heads joint t first
    let j := targetAxis heads joint t first
    by_cases equal : Nonempty (Letter (D := D) t i ≃ Letter (D := D) t j)
    · have h := shape_bond_read heads joint t i j (axes_ne heads joint t first)
        (Classical.choice equal) data extension
      apply h.iff
      intro q
      have hi := sourceAxis_constant heads joint t q first
      have hj := targetAxis_constant heads joint t q first
      have atQ := canonicalBond_at heads joint t q i j hi hj (axes_ne heads joint t first)
      rw [dite_eq_left equal] at atQ
      exact atQ
    · apply (Known.const _ False).iff
      intro q
      have hi := sourceAxis_constant heads joint t q first
      have hj := targetAxis_constant heads joint t q first
      have atQ := canonicalBond_at heads joint t q i j hi hj (axes_ne heads joint t first)
      rw [dite_eq_right equal] at atQ
      exact atQ
  · exact (Known.const _ False).iff (fun q => (inhabited ⟨q⟩).elim)

end VisitBranch

def visitActiveBond (q : heads.ActiveLiveVisit) : Prop :=
  VisitBranch.canonicalBond heads joint (heads.visitFullShape joint q) ⟨q,rfl⟩

omit [(x : X) → Fintype (J x)] in
theorem visit_active_bond_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests (fun q : heads.ActiveLiveVisit => code q.val.val) (heads.visitActiveBond joint) := by
  apply Known.from_shape (heads.visit_full_shape_read joint data arity)
  intro t
  exact (VisitBranch.canonical_bond_read heads joint t data extension).iff
    (by rintro ⟨q,rfl⟩; rfl)

def visitNumericalBond (q : Q) : Prop :=
  guardedLive heads.visitPortSectorsLive
    (guardedLive (fun q : heads.LiveVisit => heads.visitActive q.val) (heads.visitActiveBond joint)) q

omit [(x : X) → Fintype (J x)] in
theorem visit_numerical_bond_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests code (heads.visitNumericalBond joint) := by
  apply guardedLive_read heads.visitPortSectorsLive _ (heads.visit_port_sectors_live_read data ops)
  apply guardedLive_read (fun q : heads.LiveVisit => heads.visitActive q.val) _
    ((heads.visit_active_read data ops).read Subtype.val (.identity _))
  exact heads.visit_active_bond_read joint data extension arity

end Holant.Oracle.Modular.TerminalProjectors
