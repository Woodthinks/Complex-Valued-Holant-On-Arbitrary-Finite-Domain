import Holant.MachineRegisteredSiteValue
import Holant.MachineRegisteredSiteRead
import Holant.MachineRouteJobs

/-! Uniform test programmes for arbitrary rows, including bad choices.
Only the branch where all adjacent line letters agree with their
physical sector needs the numerical matrix test. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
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


open Data.TerminalLineAlphabet Oracle.Routing
attribute [local instance] Pauli.Route.sumFintype

variable {w r m : ℕ} {n : X → ℕ} (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  [∀ x, DecidableEq (J x)]
  (site : ∀ x,Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x)
    (n x) (Fintype.card D) r (J x))
  (guide : ∀ x,Oracle.Tour.Guide (n x) (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : ∀ x,(site x).Limited (guide x) w)

local notation "PN" => (fun x => Oracle.Transfer.Site.panelRegrouped (site x)
  (Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x)
  (guide x) π (limited x))


omit [(x : X) → Fintype (J x)] in
theorem siteInputs_read (data : Data.InputData enc S)
    {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y,Fin (S (t y)).nodes.entries.length)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    Tape code (fun y => Tape.array (PN (t y)).S.name)
      (fun y => heads.siteInputs (t y) bound width (site _) (guide _) π (limited _) (i y)) :=
  Data.siteScope_read d data t _ ht (Book.at_slot (data.nodes.read t ht) i hi)
    (fun y => (PN (t y)).W.name)

variable (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (line : ∀ x,heads.PointOrder x)
  {κ : X → Type} [∀ x,Field (κ x)] [∀ x,DecidableEq (κ x)]
  (f : ∀ x v,(ports (G x) v → D) → ℂ)

omit [(x : X) → Fintype (J x)] in
theorem siteValue_read (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (countRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(terminalData T G ρ e i₀ z (r y)).C × Fin (Fintype.card D)),
    Computes code (fun y => enc (r y)) → Book.Read code
      (fun y => registerBook («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (r y)) k →
    ∀ i,Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 i))
    (given : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (v : ∀ y,(S (t y)).W)
      (q : ∀ y,heads.PointBlocks (t y)) (u : ∀ y,heads.PointLines (t y)),
      Computes code (fun y => enc (t y)) →
      Book.Read code (fun y => (S (t y)).nodes) v →
      Tape code (fun y => (Data.TerminalAlphabet.sort heads.P bound (t y)).schema.row) q →
      Tape code (fun y => (Data.TerminalLineAlphabet.sort (l := d^2) heads.P
        heads.pointCount width (t y)).schema.row) u →
      (∀ y,heads.siteAligned (t y) bound (q y) (u y) (v y)) →
      Tests code (fun y => heads.pointSiteTest (t y) (pop _) bound (f _) (q y)
        (heads.permuteRow (t y) (pop _) (line _) (u y)) (v y)))
    (presented : Presented enc PN m)
    {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y,Fin (S (t y)).nodes.entries.length)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    Checkable code (fun y => (PN (t y)).S)
      (fun y z => decide (heads.siteValue (t y) (pop _) bound width (site _) (guide _)
        π (limited _) (line _) (κ (t y)) (f _) (i y) z ≠ 0)) := by
  intro Z src g y hg hy
  let r' := t ∘ g
  let v (a : Z) := (S (r' a)).nodes.order.symm (i (g a))
  let q (a : Z) : heads.PointBlocks (r' a) := (PN (r' a)).physical (y a)
  let u (a : Z) : heads.PointLines (r' a) := (PN (r' a)).lineRow (y a)
  have hr := ht.read g hg
  have hv := Book.at_slot (data.nodes.read r' hr) (fun a => i (g a)) (hi.read g hg)
  have h := presented.read r' hr
  have hq := h.physical.sortedLeft (h.wires.sortedSum h.extra) hy
  have hu := h.wires.sortedLeft h.extra (h.physical.sortedRight (h.wires.sortedSum h.extra) hy)
  let active (a : Z) := heads.siteAligned (r' a) bound (q a) (u a) (v a)
  have tested : Tests src active := heads.siteAligned_read bound width data ops countRead
    r' v q u hr hv hq hu
  apply Known.decide
  apply Known.cases active tested
  · let s := (Subtype.val : {a // active a} → Z)
    have hgood := given (r' ∘ s) (fun a => v (s a)) (fun a => q (s a)) (fun a => u (s a))
      (hr.read s (.identity _)) (hv.read s (.identity _)) (hq.read s (.identity _))
      (hu.read s (.identity _)) (fun a => a.property)
    exact hgood.iff fun _ => (heads.siteValue_ne _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · apply (Known.const _ False).iff
    intro a
    refine ⟨False.elim,fun h => a.property ?_⟩
    have test := (heads.siteValue_ne (r' a.val) (pop _) bound width (site _) (guide _) π
      (limited _) (line _) (κ _) (f _) (i (g a.val)) (y a.val)).mp h
    exact (heads.siteAligned_permute _ _ _ _ _ _ _).mp test.1

end Holant.Oracle.Modular.TerminalProjectors
