import Holant.ScalarCoverPointRead

/-! Numerical packet slots are ordered independently in each physical
sector. The matching permutation belongs to the proof of correctness.
The reader needs only the selected sector and an ordinal. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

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
local notation "Head" => Data.HeadRequest S
local notation "source₀" => (Data.wireIndex S).inspect enc


set_option genSizeOf false in
set_option genInjectivity false in
structure PointPanel where
  line : ∀ x c t j,Equiv.Perm (Fin (heads.pointCount x c t j))
  Q : ∀ (q : Head) (t : Fin d) (j : Cut.Used (heads.P q)),
    Fin (heads.pointCount q.1 q.2 t j.val) → Relay.Label D (J q.1)
  holds : ∀ (q : Head) (t : Fin d) (j : Cut.Used (heads.P q)) i,
    heads.pointHolds q t j (line q.1 q.2 t j.val i) (Q q t j i)
  read : ∀ {Y : Type} {code : Y → Oracle.Word} (r : Y → Head) (t : Fin d)
    (j : ∀ y,Cut.Used (heads.P (r y)))
    (i : ∀ y,Fin (heads.pointCount (r y).1 (r y).2 t (j y).val)),
    Computes code (fun y => source₀ (r y)) →
    Known false (fun _ => True) code (fun y => (j y).val) →
    Counts code (fun y => (i y).val) →
    MatRead code (l.pull (fun y => (r y).1)) (fun y => Q (r y) t (j y) (i y))

set_option genSizeOf false in
set_option genInjectivity false in
structure MarkedPointPanel where
  line : ∀ x c t j,Equiv.Perm (Fin (heads.pointCount x c t j))
  Q : ∀ (q : Head) (t : Fin d) (j : Cut.Used (heads.P q)), heads.PointMarked q t j.val →
    Fin (heads.pointCount q.1 q.2 t j.val) → Relay.Label D (J q.1)
  holds : ∀ (q : Head) (t : Fin d) (j : Cut.Used (heads.P q)) (h : heads.PointMarked q t j.val) i,
    heads.pointHolds q t j (line q.1 q.2 t j.val i) (Q q t j h i)
  read : ∀ {Y : Type} {code : Y → Oracle.Word} (r : Y → Head) (t : Fin d)
    (j : ∀ y,Cut.Used (heads.P (r y))) (h : ∀ y,heads.PointMarked (r y) t (j y).val)
    (i : ∀ y,Fin (heads.pointCount (r y).1 (r y).2 t (j y).val)),
    Computes code (fun y => source₀ (r y)) →
    Known false (fun _ => True) code (fun y => (j y).val) →
    Counts code (fun y => (i y).val) →
    MatRead code (l.pull (fun y => (r y).1)) (fun y => Q (r y) t (j y) (h y) (i y))

end Holant.Oracle.Modular.TerminalProjectors
