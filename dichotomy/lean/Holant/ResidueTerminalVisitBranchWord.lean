import Holant.ResidueTerminalVisitFiniteControl
import Holant.MachineTerminalJointCover

/-! A finite-control branch has a fixed product of slot alphabets. Every
incidence takes its own joint shape, including two ends of the same wire. -/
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
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

def ports : ℕ := t.1.1

def slotShape (i : Fin (ports t)) : JointFrame.Shape (Fin d) d :=
  if h : t.1.2 i < Fintype.card (JointFrame.Shape (Fin d) d) then
    (Fintype.equivFin (JointFrame.Shape (Fin d) d)).symm ⟨t.1.2 i,h⟩
  else fun _ => ⟨0,Nat.zero_lt_succ _⟩

abbrev Axis := Fin (ports t) × Fin d
abbrev Letter (i : Axis (D := D) t) := JointFrame.ShapeLetter (slotShape (D := D) t i.1) i.2
abbrev Config := Pauli.Change.Config (Letter (D := D) t)
abbrev Input := {q : heads.ActiveLiveVisit // heads.visitFullShape joint q = t}

local notation "r" => (fun q : Input heads joint t => q.val.val)
local notation "query" => (fun q : Input heads joint t => q.val.val.val)
local notation "v" => (fun q : Input heads joint t => ((S (query q).origin).formalIncidence (query q).start).1)
local notation "pb" => (fun q : Input heads joint t => (S (query q).origin).pos (v q))

def portIndex (q : Input heads joint t) (i : (S (query q).origin).I (v q)) : Fin (ports t) := by
  have h : (pb q).entries.length = ports t := congrArg Sigma.fst (congrArg Prod.fst q.property)
  exact Fin.cast h ((pb q).order i)

omit [(x : X) → Fintype (J x)] in
theorem portIndex_val (q : Input heads joint t) (i : (S (query q).origin).I (v q)) :
    (portIndex heads joint t q i).val = ((pb q).order i).val := rfl

omit [(x : X) → Fintype (J x)] in
theorem shape_at_port (q : Input heads joint t) (i : (S (query q).origin).I (v q)) :
    (joint.books ((query q).labels i)).shape ⟨heads.visitPortHead (r q) i,(r q).property i⟩ =
      slotShape (D := D) t (portIndex heads joint t q i) := by
  have eq : heads.visitShapeSignature joint (r q) = t.1 := congrArg Prod.fst q.property
  have move (a b : Oracle.Sizes) (e : a = b) (u : Fin a.1) :
      b.2 (Fin.cast (congrArg Sigma.fst e) u) = a.2 u := by
    subst b
    rfl
  have hval : t.1.2 (portIndex heads joint t q i) =
      (Fintype.equivFin (JointFrame.Shape (Fin d) d)
        (heads.visitShapeAt joint (r q) ((pb q).order i))).val :=
    move _ _ eq ((pb q).order i)
  unfold slotShape
  simp only [hval,Fin.isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]
  have movePort (k : (S (query q).origin).I (v q)) (e : k = i) :
      joint.selectedShape (heads.visitPortHead (r q) i) ((query q).labels i) ((r q).property i) =
        joint.selectedShape (heads.visitPortHead (r q) k) ((query q).labels k) ((r q).property k) := by
    subst k
    rfl
  exact movePort _ ((pb q).order.symm_apply_apply i)

def word (q : Input heads joint t) (z : Config (D := D) t)
    (i : (S (query q).origin).I (v q)) :
    Σ s : JointFrame.Shape (Fin d) d,JointFrame.ShapeWord s :=
  ⟨slotShape (D := D) t (portIndex heads joint t q i),fun j => z (portIndex heads joint t q i,j)⟩

def letters (q : Input heads joint t) (z : Config (D := D) t)
    (i : (S (query q).origin).I (v q)) : Fin d :=
  joint.dynamicDigit (heads.visitPortHead (r q)) (query q).labels (r q).property
    (word heads joint t q z) (shape_at_port heads joint t q) i

omit [(x : X) → Fintype (J x)] in
theorem letters_read (data : Data.InputData enc S) (z : Config (D := D) t) :
    Read (fun q : Input heads joint t => code (query q))
      (fun q => Book.functions (pb q) (fun _ => Book.fixed (Fin d)))
      (fun q => letters heads joint t q z) := by
  apply heads.visit_port_word_read_at joint r (.identity _) data (fun q => word heads joint t q z)
    (shape_at_port heads joint t)
  intro Y source u i hu hi
  have root : Computes source (fun y => enc ((query (u y)).origin)) :=
    Data.TerminalAlphabet.visitRequest_origin.read (query ∘ u) hu
  have readNode := (visit_node data).read (query ∘ u) hu
  have listed := (data.read (fun y => (query (u y)).origin) root).pos id
    (fun y => v (u y)) (.identity _) readNode
  have ordinal := Book.listed listed hi
  have bounded : ∀ y,((pb (u y)).order (i y)).val ≤ ports t := by
    intro y
    have h := (portIndex heads joint t (u y) (i y)).isLt
    simpa [portIndex_val] using Nat.le_of_lt h
  have known := ordinal.limited bounded
  have result := known.map (fun n => if h : n < ports t then
    (⟨slotShape (D := D) t ⟨n,h⟩,fun j => z (⟨n,h⟩,j)⟩ :
      Σ s : JointFrame.Shape (Fin d) d,JointFrame.ShapeWord s)
    else ⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩,fun _ => ⟨0,by simp⟩⟩)
  exact result.cong fun y => by
    have lt : ((pb (u y)).order (i y)).val < ports t :=
      (portIndex heads joint t (u y) (i y)).isLt
    split
    · rfl
    · contradiction


def portEquiv (q : Input heads joint t) : (S (query q).origin).I (v q) ≃ Fin (ports t) :=
  (pb q).order.trans (finCongr (congrArg Sigma.fst (congrArg Prod.fst q.property)))

omit [(x : X) → Fintype (J x)] in
theorem portEquiv_apply (q : Input heads joint t) (i : (S (query q).origin).I (v q)) :
    portEquiv heads joint t q i = portIndex heads joint t q i := rfl

omit [(x : X) → Fintype (J x)] in
/-- The fixed branch word ranges over every sector carrier separately at
all incidences, including both incidences of a loop. -/
theorem letters_cover (q : Input heads joint t)
    (a : ∀ i,Oracle.Chart.SectorCarrier
      (joint.sectors.size (heads.visitPortHead (r q) i) ((query q).labels i))) :
    ∃ z : Config (D := D) t,∀ i,letters heads joint t q z i =
      joint.sectors.padLetter (heads.visitPortHead (r q) i) ((query q).labels i) (a i) := by
  let E := portEquiv heads joint t q
  let raw (i : (S (query q).origin).I (v q)) :=
    joint.carrierWord (heads.visitPortHead (r q)) ((query q).labels) (r q).property a i
  let T' (k : Fin (ports t)) := JointFrame.ShapeWord (slotShape (D := D) t k)
  have splitWord (i : (S (query q).origin).I (v q)) :
      ∃ f : T' (E i), (⟨slotShape (D := D) t (E i),f⟩ :
        Σ s : JointFrame.Shape (Fin d) d,JointFrame.ShapeWord s) = raw i := by
    have eq : (raw i).1 = slotShape (D := D) t (E i) := shape_at_port heads joint t q i
    refine ⟨cast (congrArg JointFrame.ShapeWord eq) (raw i).2, Sigma.ext eq.symm ?_⟩
    exact cast_heq _ _
  choose packed eq using splitWord
  let table := Equiv.piCongrLeft T' E packed
  let z : Config (D := D) t := fun k => table k.1 k.2
  have rawEq : word heads joint t q z = raw := by
    funext i
    change (⟨slotShape (D := D) t (E i),table (E i)⟩ :
      Σ s : JointFrame.Shape (Fin d) d,JointFrame.ShapeWord s) = raw i
    rw [show table (E i) = packed i from Equiv.piCongrLeft_apply_apply T' E packed i]
    exact eq i
  refine ⟨z,?_⟩
  intro i
  have keep (w : (S (query q).origin).I (v q) →
      Σ s : JointFrame.Shape (Fin d) d,JointFrame.ShapeWord s) (eq : w = raw)
      (hw : ∀ r₀,(joint.books ((query q).labels r₀)).shape
        ⟨heads.visitPortHead (r q) r₀,(r q).property r₀⟩ = (w r₀).1) :
      joint.dynamicDigit (heads.visitPortHead (r q)) (query q).labels (r q).property w hw i =
        joint.sectors.padLetter (heads.visitPortHead (r q) i) ((query q).labels i) (a i) := by
    subst w
    exact joint.dynamicDigit_carrierWord (heads.visitPortHead (r q))
      ((query q).labels) (r q).property a i
  exact keep _ rawEq (shape_at_port heads joint t q)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
