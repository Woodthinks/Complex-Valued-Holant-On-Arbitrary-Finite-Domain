import Holant.MachineRegisteredSiteTest

/-! Every incident line test can be read from the two input rows.
The index used to read the paired letter is the physical edge name,
even when several incidences have the same edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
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


open Data.TerminalLineAlphabet Channel.Filtration.Physical
variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)

omit [(x : X) → Fintype (J x)] in
theorem siteAligned_read (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (countRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(terminalData T G ρ e i₀ z (r y)).C × Fin (Fintype.card D)),
    Computes code (fun y => enc (r y)) → Book.Read code
      (fun y => registerBook («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (r y)) k →
    ∀ i,Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 i))
    {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y,(S (r y)).W)
    (q : ∀ y,heads.PointBlocks (r y)) (u : ∀ y,heads.PointLines (r y))
    (hr : Computes code (fun y => enc (r y)))
    (hv : Book.Read code (fun y => (S (r y)).nodes) v)
    (hq : Tape code (fun y => (Data.TerminalAlphabet.sort heads.P bound (r y)).schema.row) q)
    (hu : Tape code
      (fun y => (sort (l := d^2) heads.P heads.pointCount width (r y)).schema.row) u) :
    Tests code (fun y => heads.siteAligned (r y) bound (q y) (u y) (v y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let zq (y : Y) : Data.TerminalAlphabet.Queries heads.P bound := ⟨r y,q y⟩
  have read : Computes code
      (fun y => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (zq y)) :=
    hr.field hq.build
  have letters := catalog (l := d^2) heads.P heads.pointCount data ops heads.pRead countRead width
  unfold siteAligned
  apply Book.all (data.pos r v hr hv)
  intro Z src s i hs hi
  obtain ⟨wire,_⟩ := data.pin (r ∘ s) (fun y => v (s y)) i (hr.read s hs) (hv.read s hs) hi
  refine Known.all fun t => ?_
  let k (y : Z) := (edge (S (r (s y))).pin (v (s y)) (i y),t)
  have hk : Book.Read src (fun y => registerBook («S» := S) (a := d) (r (s y))) k :=
    Book.pair wire (show Book.Read src (fun _ => Book.fin d) (fun _ => t) from Builds.const _ _)
  have word := (letters.read (r ∘ s) (hr.read s hs)).cell (hu.read s hs) hk
  have active := test_packet_valid (l := d^2) heads.P heads.pointCount data ops heads.pRead
    countRead bound (zq ∘ s) k (fun y => u (s y) (k y)) (read.read s hs) hk word.finite
  exact active.iff fun y =>
    (sameSector_iff (l := d^2) heads.P heads.pointCount bound (zq (s y)) (k y) _).symm

end Holant.Oracle.Modular.TerminalProjectors
