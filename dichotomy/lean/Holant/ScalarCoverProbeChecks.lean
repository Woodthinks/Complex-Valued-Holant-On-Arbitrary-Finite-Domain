import Holant.ScalarCoverProbeSeries
import Holant.ScalarCoverProbeSite

/-! Verification of the registered-site membership predicate using
only measured data. The same test covers live and empty words. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R₀ : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L:=UniformNormalMenus.bookPalette D b M N)
    (E:=UniformNormalMenus.bookExclusions D b M N
      (UniformNormalMenus.coverExclusions D b M N R₀ positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet Oracle.Chart.Weyl Oracle.Chart.Transfer Pauli.Sites.Selection
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
variable (panel : heads.PointPanel) {w : ℕ} (bound : Fintype.card D ≤ w)

  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (ops : l.RingOps false (fun _ => True) enc)
  (countRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(terminalData T G ρ e i₀ z (r y)).C × Fin (Fintype.card D)),
    Computes code (fun y => enc (r y)) → Read code
      (fun y => registerBook («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (r y)) k →
    ∀ i,Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 i))


include data ops countRead in
theorem probeSite_read (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)
    (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
    {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] (large : ∀ x,d < p x)
    (codes : ∀ x,heads.DirectCodes x) (extension : Extension.Indexed enc e l)
    {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y,(S (r y)).W)
    (q : ∀ y,heads.PointBlocks (r y)) (u : ∀ y,heads.PointLines (r y))
    (hr : Computes code (fun y => enc (r y)))
    (hv : Book.Read code (fun y => (S (r y)).nodes) v)
    (hq : Tape code (fun y => (Data.TerminalAlphabet.sort heads.P bound (r y)).schema.row) q)
    (hu : Tape code (fun y =>
      (sort (l:=d^2) heads.P heads.pointCount width (r y)).schema.row) u)
    (aligned : ∀ y,heads.siteAligned (r y) bound (q y) (u y) (v y)) :
    Tests code (fun y => heads.pointSiteTest (r y) (pop _) bound (heads.bookInput book _)
      (q y) (heads.permuteRow (r y) (pop _) (panel.line _) (u y)) (v y)) := by
  refine (heads.probeSeries_read panel bound width data ops countRead
    r v q u hr hv hq hu pop large codes aligned).elim fun R probe => ?_
  have sector : Data.ProbePorts code (l.pull r) (S ∘ r) v
      (fun y => heads.probeCut (r y) (Data.TerminalAlphabet.chosen heads.P bound ⟨r y,q y⟩) (v y)) :=
    heads.probeCuts_read bound data ops r v q hr hv hq
  let _ (y : Y) : Algebra ((S ∘ r) y).K (J (r y)) :=
    inferInstanceAs (Algebra (K (r y)) (J (r y)))
  have proof := (data.read r hr).test_probes (e:=l.pull r) (R:=R)
    (P:=fun y => heads.probeCut (r y) (Data.TerminalAlphabet.chosen heads.P bound ⟨r y,q y⟩) (v y))
    (extension.read r hr) hv
    (fun {_ _} s i hs hi => sector s i hs hi)
    (fun {_ _} s i hs hi => probe.1 s i hs hi)
  apply proof.iff
  intro y
  have valid := (heads.siteAligned_permute (r y) (pop _) (panel.line _) bound (q y) (u y) (v y)).mpr
    (aligned y)
  exact heads.probeSite_iff book (r y) (pop _) bound (q y) _ (v y) valid (R y) (probe.2 y)

end Holant.Oracle.Modular.TerminalProjectors
